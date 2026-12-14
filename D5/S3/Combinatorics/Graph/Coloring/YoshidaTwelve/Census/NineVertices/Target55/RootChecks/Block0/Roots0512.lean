/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0512
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0512.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0512

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1521), (1, leaf 1522)],
  branch [(0, leaf 1334), (1, leaf 1523)],
  branch [(0, leaf 1314), (1, leaf 1315), (3, leaf 1316), (7, leaf 1524)],
  branch [(0, leaf 1525), (1, leaf 1526)],
  branch [(0, leaf 1521), (1, leaf 1522)],
  branch [(0, leaf 1519), (1, leaf 1520)],
  branch [(0, leaf 1521), (1, leaf 1522)],
  branch [(0, leaf 1334), (1, leaf 1523)],
  branch [(0, leaf 1519), (1, leaf 1520)],
  branch [(0, leaf 1521), (1, leaf 1522)],
  branch [(0, leaf 1334), (1, leaf 1523)],
  branch [(0, leaf 1314), (1, leaf 1315), (3, leaf 1316), (7, leaf 1524)],
  branch [(0, leaf 1521), (1, leaf 1522)],
  branch [(0, leaf 1527), (1, leaf 1528)],
  branch [(0, leaf 1525), (1, leaf 1526)],
  branch [(0, leaf 1521), (1, leaf 1522)],
  branch [(0, leaf 1525), (1, leaf 1526)],
  branch [(0, leaf 1521), (1, leaf 1522)],
  branch [(0, leaf 1519), (1, leaf 1520)],
  branch [(0, leaf 1521), (1, leaf 1522)],
  branch [(0, leaf 1334), (1, leaf 1523)],
  branch [(0, leaf 1529), (1, leaf 1530)],
  branch [(0, leaf 1527), (1, leaf 1528)],
  branch [(0, leaf 1525), (1, leaf 1526)],
  branch [(0, leaf 1521), (1, leaf 1522)],
  branch [(0, leaf 1531), (128, branch [(0, leaf 1080), (1, leaf 1081)]), (129, leaf 1532), (130, leaf 1533), (131, leaf 1534), (132, leaf 1535), (135, leaf 1536), (136, leaf 1537), (143, leaf 1538), (144, leaf 1383), (160, branch [(0, leaf
    1080), (1, leaf 1081)]), (192, branch [(0, leaf 1080), (1, leaf 1081)]), (224, branch [(0, leaf 1080), (1, leaf 1081)])],
  branch [(0, leaf 1167), (1, leaf 1168), (3, leaf 1169), (7, leaf 1170), (15, leaf 1171), (31, leaf 1172)],
  branch [(0, leaf 1173), (1, leaf 1174), (3, leaf 1175), (7, leaf 1176)],
  branch [(0, leaf 1149), (1, leaf 1150), (3, leaf 1151), (7, leaf 1152), (15, leaf 1539), (31, leaf 1154)],
  branch [(0, leaf 1159), (1, leaf 1160), (3, leaf 1161), (7, leaf 1162), (15, leaf 1163), (31, leaf 1164), (63, leaf 1165), (127, leaf 1540), (255, branch [(0, leaf 1050), (1, leaf 1082)])],
  branch [(0, leaf 1155), (1, leaf 1156), (3, leaf 1157), (7, leaf 1541), (15, leaf 1542), (31, leaf 1543)],
  branch [(0, leaf 1183), (1, leaf 1184), (3, leaf 1185), (7, leaf 1186)],
  branch [(0, leaf 1187), (1, leaf 1188), (3, leaf 1544), (7, leaf 1190), (15, leaf 1191), (31, leaf 1172)],
  branch [(0, leaf 1192), (1, leaf 1193), (3, leaf 1194), (7, leaf 1176)],
  branch [(0, leaf 1149), (1, leaf 1150), (3, leaf 1151), (7, leaf 1152), (15, leaf 1539), (31, leaf 1154)],
  branch [(0, leaf 1177), (1, leaf 1178), (3, leaf 1179), (7, leaf 1180), (15, leaf 1545), (31, leaf 1182)],
  branch [(0, leaf 1155), (1, leaf 1156), (3, leaf 1157), (7, leaf 1158)],
  branch [(0, leaf 1546), (1, leaf 1196), (2, leaf 1197), (3, leaf 1198), (7, leaf 1199)],
  branch [(0, leaf 1200), (1, leaf 1201), (2, leaf 1202), (3, leaf 1203), (7, leaf 1204), (15, leaf 1205), (31, leaf 1172)],
  branch [(0, leaf 1547), (1, leaf 1548), (2, leaf 1549), (3, leaf 1550), (7, leaf 1176)],
  branch [(0, leaf 1551), (1, leaf 1207), (128, branch [(0, leaf 1052), (1, leaf 1053), (3, leaf 1054), (7, leaf 1055)]), (129, branch [(0, leaf 1056), (1, leaf 1057), (3, leaf 1083)]), (130, branch [(0, leaf 1060), (1, leaf 1084)]), (131,
    branch [(0, leaf 1063), (1, leaf 1085)]), (132, leaf 1208), (133, leaf 1209), (135, leaf 1210), (136, leaf 1211), (137, leaf 1212), (139, leaf 1213), (143, leaf 1552), (144, leaf 1215), (145, leaf 1216), (147, leaf 1217), (160, branch
    [(0, leaf 1052), (1, leaf 1067)]), (161, branch [(0, leaf 1056), (1, leaf 1068)]), (162, branch [(0, leaf 1060), (1, leaf 1084)]), (163, branch [(0, leaf 1063), (1, leaf 1085)]), (192, branch [(0, leaf 1052), (1, leaf 1070)]), (193,
    branch [(0, leaf 1056), (1, leaf 1071)]), (194, branch [(0, leaf 1060), (1, leaf 1084)]), (195, branch [(0, leaf 1063), (1, leaf 1085)]), (224, branch [(0, leaf 1052), (1, leaf 1067)]), (225, branch [(0, leaf 1056), (1, leaf 1068)]),
    (226, branch [(0, leaf 1060), (1, leaf 1084)]), (227, branch [(0, leaf 1063), (1, leaf 1085)])],
  branch [(0, leaf 1260), (1, leaf 1261), (3, leaf 1262), (7, leaf 1263), (15, leaf 1264), (31, leaf 1553)],
  branch [(0, leaf 1266), (1, leaf 1267)],
  branch [(0, leaf 1268), (1, leaf 1237)],
  branch [(0, leaf 1224), (1, leaf 1225), (3, leaf 1226), (7, leaf 1227), (15, leaf 1228), (31, leaf 1229)],
  branch [(0, leaf 1269), (1, leaf 1270), (3, leaf 1271), (7, leaf 1272), (15, leaf 1273), (31, leaf 1554)],
  branch [(0, leaf 1275), (1, leaf 1276), (3, leaf 1277), (7, leaf 1278), (15, leaf 1279), (31, leaf 1555)],
  branch [(0, leaf 1230), (1, leaf 1231), (3, leaf 1232), (7, leaf 1233), (15, leaf 1234), (31, leaf 1235)],
  branch [(0, leaf 1250), (1, leaf 1281)],
  branch [(0, leaf 1244), (1, leaf 1237)],
  branch [(0, leaf 1282), (1, leaf 1283), (3, leaf 1284), (7, leaf 1285), (15, leaf 1286), (31, leaf 1287)],
  branch [(0, leaf 1218), (1, leaf 1219), (3, leaf 1220), (7, leaf 1221), (15, leaf 1222), (31, leaf 1223)],
  branch [(0, leaf 1250), (1, leaf 1251), (3, leaf 1252), (7, leaf 1253), (15, leaf 1254), (31, leaf 1555)],
  branch [(0, leaf 1236), (1, leaf 1255), (3, leaf 1256), (7, leaf 1257), (15, leaf 1258), (31, leaf 1235)],
  branch [(0, leaf 1244), (1, leaf 1237)],
  branch [(0, leaf 1289), (1, leaf 1290)],
  branch [(0, leaf 1291), (1, leaf 1292), (3, leaf 1293), (7, leaf 1294), (15, leaf 1295), (31, leaf 1553)],
  branch [(0, leaf 1266), (1, leaf 1267)],
  branch [(0, leaf 1296), (1, leaf 1281)],
  branch [(0, leaf 1268), (1, leaf 1237)],
  branch [(0, leaf 1224), (1, leaf 1225), (3, leaf 1226), (7, leaf 1227), (15, leaf 1228), (31, leaf 1229)],
  branch [(0, leaf 1269), (1, leaf 1270), (3, leaf 1271), (7, leaf 1272), (15, leaf 1273), (31, leaf 1554)],
  branch [(0, leaf 1230), (1, leaf 1231), (3, leaf 1232), (7, leaf 1233), (15, leaf 1234), (31, leaf 1235)],
  branch [(0, leaf 1250), (1, leaf 1281)],
  branch [(0, leaf 1236), (1, leaf 1237)],
  branch [(0, leaf 1297), (1, leaf 1298)],
  branch [(0, leaf 1299), (1, leaf 1300), (2, leaf 1301), (3, leaf 1302), (7, leaf 1303), (15, leaf 1304), (31, leaf 1553)],
  branch [(0, leaf 1266), (1, leaf 1267)],
  branch [(0, leaf 1268), (1, leaf 1237)],
  branch [(0, leaf 1305), (128, branch [(0, leaf 1073), (1, leaf 1074)]), (129, leaf 1306), (130, leaf 1307), (131, leaf 1308), (132, leaf 1309), (135, leaf 1310), (136, leaf 1556), (143, leaf 1557), (144, leaf 1558), (160, branch [(0, leaf
    1073), (1, leaf 1074)]), (192, branch [(0, leaf 1073), (1, leaf 1074)]), (224, branch [(0, leaf 1073), (1, leaf 1074)])],
  branch [(0, leaf 1346), (1, leaf 1347), (3, leaf 1348), (7, leaf 1349), (15, leaf 1350), (31, leaf 1351)],
  branch [(0, leaf 1352), (1, leaf 1353)],
  branch [(0, leaf 1320), (1, leaf 1321), (3, leaf 1322), (7, leaf 1323), (15, leaf 1324), (31, leaf 1325)],
  branch [(0, leaf 1354), (1, leaf 1355), (3, leaf 1356), (7, leaf 1357), (15, leaf 1358), (31, leaf 1333)],
  branch [(0, leaf 1314), (1, leaf 1326)],
  branch [(0, leaf 1327), (1, leaf 1328)],
  branch [(0, leaf 1334), (1, leaf 1341)],
  branch [(0, leaf 1359), (1, leaf 1360)],
  branch [(0, leaf 1361), (1, leaf 1362), (3, leaf 1363), (7, leaf 1364), (15, leaf 1365), (31, leaf 1351)],
  branch [(0, leaf 1352), (1, leaf 1353)],
  branch [(0, leaf 1366), (1, leaf 1328)],
  branch [(0, leaf 1320), (1, leaf 1321), (3, leaf 1322), (7, leaf 1323), (15, leaf 1324), (31, leaf 1325)],
  branch [(0, leaf 1314), (1, leaf 1326)],
  branch [(0, leaf 1327), (1, leaf 1328)],
  branch [(0, leaf 1367), (1, leaf 1368)],
  branch [(0, leaf 1369), (1, leaf 1370), (2, leaf 1371), (3, leaf 1372), (7, leaf 1373), (15, leaf 1374), (31, leaf 1351)],
  branch [(0, leaf 1352), (1, leaf 1353)],
  branch [(0, leaf 1375), (128, branch [(0, leaf 1075), (1, leaf 1076)]), (129, leaf 1376), (130, leaf 1377), (131, leaf 1378), (132, leaf 1379), (135, leaf 1559), (136, leaf 1381), (144, leaf 1383), (160, branch [(0, leaf 1075), (1, leaf
    1076)]), (192, branch [(0, leaf 1075), (1, leaf 1076)]), (224, branch [(0, leaf 1075), (1, leaf 1076)])],
  branch [(0, leaf 1560), (1, leaf 1561), (3, leaf 1562), (7, leaf 1563), (15, leaf 1564), (31, leaf 1565)],
  branch [(0, leaf 1566), (1, leaf 1567)],
  branch [(0, leaf 1568), (1, leaf 1569)],
  branch [(0, leaf 1570), (1, leaf 1571), (3, leaf 1572), (7, leaf 1573), (15, leaf 1574), (31, leaf 1565)],
  branch [(0, leaf 1566), (1, leaf 1567)],
  branch [(0, leaf 1575), (1, leaf 1576)],
  branch [(0, leaf 1560), (1, leaf 1561), (3, leaf 1562), (7, leaf 1563), (15, leaf 1564), (31, leaf 1565)],
  branch [(0, leaf 1566), (1, leaf 1567)],
  branch [(0, leaf 1503), (1, leaf 1504)],
  branch [(0, leaf 1568), (1, leaf 1569)],
  branch [(0, leaf 1577), (1, leaf 1578), (2, leaf 1579), (3, leaf 1580), (7, leaf 1581), (15, leaf 1582), (31, leaf 1565)],
  branch [(0, leaf 1566), (1, leaf 1567)],
  branch [(0, leaf 1575), (1, leaf 1576)],
  branch [(0, leaf 1583), (128, branch [(0, leaf 1086), (1, leaf 1087)]), (129, leaf 1584), (130, leaf 1585), (131, leaf 1586), (132, leaf 1587), (135, leaf 1588), (136, leaf 1589), (144, leaf 1590), (160, branch [(0, leaf 1086), (1, leaf
    1087)]), (192, branch [(0, leaf 1086), (1, leaf 1087)]), (224, branch [(0, leaf 1086), (1, leaf 1087)])],
  branch [(0, leaf 1591), (1, leaf 1592)],
  branch [(0, leaf 1593), (1, leaf 1594)],
  branch [(0, leaf 1595), (1, leaf 1596)],
  branch [(0, leaf 1597), (1, leaf 1598)],
  branch [(0, leaf 1599), (1, leaf 1600)],
  branch [(0, leaf 1591), (1, leaf 1592)],
  branch [(0, leaf 1593), (1, leaf 1594)],
  branch [(0, leaf 1595), (1, leaf 1596)],
  branch [(0, leaf 1591), (1, leaf 1592)],
  branch [(0, leaf 1593), (1, leaf 1594)],
  branch [(0, leaf 1595), (1, leaf 1596)],
  branch [(0, leaf 1597), (1, leaf 1598)],
  branch [(0, leaf 1601), (1, leaf 1602)],
  branch [(0, leaf 1599), (1, leaf 1600)],
  branch [(0, leaf 1591), (1, leaf 1592)],
  branch [(0, leaf 1593), (1, leaf 1594)],
  branch [(0, leaf 1595), (1, leaf 1596)],
  branch [(0, leaf 1603), (128, branch [(0, leaf 1080), (1, leaf 1088)]), (129, leaf 1604), (130, leaf 1605), (131, leaf 1606), (132, leaf 1607), (136, leaf 1608), (144, leaf 1518), (160, branch [(0, leaf 1080), (1, leaf 1088)]), (192,
    branch [(0, leaf 1080), (1, leaf 1088)]), (224, branch [(0, leaf 1080), (1, leaf 1088)])],
  branch [(0, leaf 1412), (1, leaf 1413), (3, leaf 1414), (7, leaf 1415), (15, leaf 1416), (31, leaf 1417)],
  branch [(0, leaf 1418), (1, leaf 1419)],
  branch [(0, leaf 1429), (1, leaf 1430)],
  branch [(0, leaf 1431), (1, leaf 1432), (3, leaf 1433), (7, leaf 1434), (15, leaf 1435), (31, leaf 1417)],
  branch [(0, leaf 1418), (1, leaf 1419)],
  branch [(0, leaf 1420), (1, leaf 1421)],
  branch [(0, leaf 1412), (1, leaf 1413), (3, leaf 1414), (7, leaf 1415), (15, leaf 1416), (31, leaf 1417)],
  branch [(0, leaf 1418), (1, leaf 1419)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 512) (leaf 0))

private theorem checked512_516 (i : Nat) (hl : 512 ≤ i) (hh : i < 516) :
    checkRoot i = true :=
  checkBlock_sound (start := 512) (count := 4) rfl i hl hh
private theorem checked516_520 (i : Nat) (hl : 516 ≤ i) (hh : i < 520) :
    checkRoot i = true :=
  checkBlock_sound (start := 516) (count := 4) rfl i hl hh
private theorem checked512_520 (i : Nat) (hl : 512 ≤ i) (hh : i < 520) :
    checkRoot i = true :=
  replay_split checked512_516 checked516_520 i hl hh
private theorem checked520_524 (i : Nat) (hl : 520 ≤ i) (hh : i < 524) :
    checkRoot i = true :=
  checkBlock_sound (start := 520) (count := 4) rfl i hl hh
private theorem checked524_528 (i : Nat) (hl : 524 ≤ i) (hh : i < 528) :
    checkRoot i = true :=
  checkBlock_sound (start := 524) (count := 4) rfl i hl hh
private theorem checked520_528 (i : Nat) (hl : 520 ≤ i) (hh : i < 528) :
    checkRoot i = true :=
  replay_split checked520_524 checked524_528 i hl hh
private theorem checked512_528 (i : Nat) (hl : 512 ≤ i) (hh : i < 528) :
    checkRoot i = true :=
  replay_split checked512_520 checked520_528 i hl hh
private theorem checked528_532 (i : Nat) (hl : 528 ≤ i) (hh : i < 532) :
    checkRoot i = true :=
  checkBlock_sound (start := 528) (count := 4) rfl i hl hh
private theorem checked532_536 (i : Nat) (hl : 532 ≤ i) (hh : i < 536) :
    checkRoot i = true :=
  checkBlock_sound (start := 532) (count := 4) rfl i hl hh
private theorem checked528_536 (i : Nat) (hl : 528 ≤ i) (hh : i < 536) :
    checkRoot i = true :=
  replay_split checked528_532 checked532_536 i hl hh
private theorem checked536_540 (i : Nat) (hl : 536 ≤ i) (hh : i < 540) :
    checkRoot i = true :=
  checkBlock_sound (start := 536) (count := 4) rfl i hl hh
private theorem checked540_544 (i : Nat) (hl : 540 ≤ i) (hh : i < 544) :
    checkRoot i = true :=
  checkBlock_sound (start := 540) (count := 4) rfl i hl hh
private theorem checked536_544 (i : Nat) (hl : 536 ≤ i) (hh : i < 544) :
    checkRoot i = true :=
  replay_split checked536_540 checked540_544 i hl hh
private theorem checked528_544 (i : Nat) (hl : 528 ≤ i) (hh : i < 544) :
    checkRoot i = true :=
  replay_split checked528_536 checked536_544 i hl hh
private theorem checked512_544 (i : Nat) (hl : 512 ≤ i) (hh : i < 544) :
    checkRoot i = true :=
  replay_split checked512_528 checked528_544 i hl hh
private theorem checked544_548 (i : Nat) (hl : 544 ≤ i) (hh : i < 548) :
    checkRoot i = true :=
  checkBlock_sound (start := 544) (count := 4) rfl i hl hh
private theorem checked548_552 (i : Nat) (hl : 548 ≤ i) (hh : i < 552) :
    checkRoot i = true :=
  checkBlock_sound (start := 548) (count := 4) rfl i hl hh
private theorem checked544_552 (i : Nat) (hl : 544 ≤ i) (hh : i < 552) :
    checkRoot i = true :=
  replay_split checked544_548 checked548_552 i hl hh
private theorem checked552_556 (i : Nat) (hl : 552 ≤ i) (hh : i < 556) :
    checkRoot i = true :=
  checkBlock_sound (start := 552) (count := 4) rfl i hl hh
private theorem checked556_560 (i : Nat) (hl : 556 ≤ i) (hh : i < 560) :
    checkRoot i = true :=
  checkBlock_sound (start := 556) (count := 4) rfl i hl hh
private theorem checked552_560 (i : Nat) (hl : 552 ≤ i) (hh : i < 560) :
    checkRoot i = true :=
  replay_split checked552_556 checked556_560 i hl hh
private theorem checked544_560 (i : Nat) (hl : 544 ≤ i) (hh : i < 560) :
    checkRoot i = true :=
  replay_split checked544_552 checked552_560 i hl hh
private theorem checked560_564 (i : Nat) (hl : 560 ≤ i) (hh : i < 564) :
    checkRoot i = true :=
  checkBlock_sound (start := 560) (count := 4) rfl i hl hh
private theorem checked564_568 (i : Nat) (hl : 564 ≤ i) (hh : i < 568) :
    checkRoot i = true :=
  checkBlock_sound (start := 564) (count := 4) rfl i hl hh
private theorem checked560_568 (i : Nat) (hl : 560 ≤ i) (hh : i < 568) :
    checkRoot i = true :=
  replay_split checked560_564 checked564_568 i hl hh
private theorem checked568_572 (i : Nat) (hl : 568 ≤ i) (hh : i < 572) :
    checkRoot i = true :=
  checkBlock_sound (start := 568) (count := 4) rfl i hl hh
private theorem checked572_576 (i : Nat) (hl : 572 ≤ i) (hh : i < 576) :
    checkRoot i = true :=
  checkBlock_sound (start := 572) (count := 4) rfl i hl hh
private theorem checked568_576 (i : Nat) (hl : 568 ≤ i) (hh : i < 576) :
    checkRoot i = true :=
  replay_split checked568_572 checked572_576 i hl hh
private theorem checked560_576 (i : Nat) (hl : 560 ≤ i) (hh : i < 576) :
    checkRoot i = true :=
  replay_split checked560_568 checked568_576 i hl hh
private theorem checked544_576 (i : Nat) (hl : 544 ≤ i) (hh : i < 576) :
    checkRoot i = true :=
  replay_split checked544_560 checked560_576 i hl hh
private theorem checked512_576 (i : Nat) (hl : 512 ≤ i) (hh : i < 576) :
    checkRoot i = true :=
  replay_split checked512_544 checked544_576 i hl hh
private theorem checked576_580 (i : Nat) (hl : 576 ≤ i) (hh : i < 580) :
    checkRoot i = true :=
  checkBlock_sound (start := 576) (count := 4) rfl i hl hh
private theorem checked580_584 (i : Nat) (hl : 580 ≤ i) (hh : i < 584) :
    checkRoot i = true :=
  checkBlock_sound (start := 580) (count := 4) rfl i hl hh
private theorem checked576_584 (i : Nat) (hl : 576 ≤ i) (hh : i < 584) :
    checkRoot i = true :=
  replay_split checked576_580 checked580_584 i hl hh
private theorem checked584_588 (i : Nat) (hl : 584 ≤ i) (hh : i < 588) :
    checkRoot i = true :=
  checkBlock_sound (start := 584) (count := 4) rfl i hl hh
private theorem checked588_592 (i : Nat) (hl : 588 ≤ i) (hh : i < 592) :
    checkRoot i = true :=
  checkBlock_sound (start := 588) (count := 4) rfl i hl hh
private theorem checked584_592 (i : Nat) (hl : 584 ≤ i) (hh : i < 592) :
    checkRoot i = true :=
  replay_split checked584_588 checked588_592 i hl hh
private theorem checked576_592 (i : Nat) (hl : 576 ≤ i) (hh : i < 592) :
    checkRoot i = true :=
  replay_split checked576_584 checked584_592 i hl hh
private theorem checked592_596 (i : Nat) (hl : 592 ≤ i) (hh : i < 596) :
    checkRoot i = true :=
  checkBlock_sound (start := 592) (count := 4) rfl i hl hh
private theorem checked596_600 (i : Nat) (hl : 596 ≤ i) (hh : i < 600) :
    checkRoot i = true :=
  checkBlock_sound (start := 596) (count := 4) rfl i hl hh
private theorem checked592_600 (i : Nat) (hl : 592 ≤ i) (hh : i < 600) :
    checkRoot i = true :=
  replay_split checked592_596 checked596_600 i hl hh
private theorem checked600_604 (i : Nat) (hl : 600 ≤ i) (hh : i < 604) :
    checkRoot i = true :=
  checkBlock_sound (start := 600) (count := 4) rfl i hl hh
private theorem checked604_608 (i : Nat) (hl : 604 ≤ i) (hh : i < 608) :
    checkRoot i = true :=
  checkBlock_sound (start := 604) (count := 4) rfl i hl hh
private theorem checked600_608 (i : Nat) (hl : 600 ≤ i) (hh : i < 608) :
    checkRoot i = true :=
  replay_split checked600_604 checked604_608 i hl hh
private theorem checked592_608 (i : Nat) (hl : 592 ≤ i) (hh : i < 608) :
    checkRoot i = true :=
  replay_split checked592_600 checked600_608 i hl hh
private theorem checked576_608 (i : Nat) (hl : 576 ≤ i) (hh : i < 608) :
    checkRoot i = true :=
  replay_split checked576_592 checked592_608 i hl hh
private theorem checked608_612 (i : Nat) (hl : 608 ≤ i) (hh : i < 612) :
    checkRoot i = true :=
  checkBlock_sound (start := 608) (count := 4) rfl i hl hh
private theorem checked612_616 (i : Nat) (hl : 612 ≤ i) (hh : i < 616) :
    checkRoot i = true :=
  checkBlock_sound (start := 612) (count := 4) rfl i hl hh
private theorem checked608_616 (i : Nat) (hl : 608 ≤ i) (hh : i < 616) :
    checkRoot i = true :=
  replay_split checked608_612 checked612_616 i hl hh
private theorem checked616_620 (i : Nat) (hl : 616 ≤ i) (hh : i < 620) :
    checkRoot i = true :=
  checkBlock_sound (start := 616) (count := 4) rfl i hl hh
private theorem checked620_624 (i : Nat) (hl : 620 ≤ i) (hh : i < 624) :
    checkRoot i = true :=
  checkBlock_sound (start := 620) (count := 4) rfl i hl hh
private theorem checked616_624 (i : Nat) (hl : 616 ≤ i) (hh : i < 624) :
    checkRoot i = true :=
  replay_split checked616_620 checked620_624 i hl hh
private theorem checked608_624 (i : Nat) (hl : 608 ≤ i) (hh : i < 624) :
    checkRoot i = true :=
  replay_split checked608_616 checked616_624 i hl hh
private theorem checked624_628 (i : Nat) (hl : 624 ≤ i) (hh : i < 628) :
    checkRoot i = true :=
  checkBlock_sound (start := 624) (count := 4) rfl i hl hh
private theorem checked628_632 (i : Nat) (hl : 628 ≤ i) (hh : i < 632) :
    checkRoot i = true :=
  checkBlock_sound (start := 628) (count := 4) rfl i hl hh
private theorem checked624_632 (i : Nat) (hl : 624 ≤ i) (hh : i < 632) :
    checkRoot i = true :=
  replay_split checked624_628 checked628_632 i hl hh
private theorem checked632_636 (i : Nat) (hl : 632 ≤ i) (hh : i < 636) :
    checkRoot i = true :=
  checkBlock_sound (start := 632) (count := 4) rfl i hl hh
private theorem checked636_640 (i : Nat) (hl : 636 ≤ i) (hh : i < 640) :
    checkRoot i = true :=
  checkBlock_sound (start := 636) (count := 4) rfl i hl hh
private theorem checked632_640 (i : Nat) (hl : 632 ≤ i) (hh : i < 640) :
    checkRoot i = true :=
  replay_split checked632_636 checked636_640 i hl hh
private theorem checked624_640 (i : Nat) (hl : 624 ≤ i) (hh : i < 640) :
    checkRoot i = true :=
  replay_split checked624_632 checked632_640 i hl hh
private theorem checked608_640 (i : Nat) (hl : 608 ≤ i) (hh : i < 640) :
    checkRoot i = true :=
  replay_split checked608_624 checked624_640 i hl hh
private theorem checked576_640 (i : Nat) (hl : 576 ≤ i) (hh : i < 640) :
    checkRoot i = true :=
  replay_split checked576_608 checked608_640 i hl hh
private theorem checked512_640 (i : Nat) (hl : 512 ≤ i) (hh : i < 640) :
    checkRoot i = true :=
  replay_split checked512_576 checked576_640 i hl hh

theorem covered (i : Nat) (hl : 512 ≤ i)
    (hh : i < 640) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked512_640 i hl hh)

set_option linter.style.longLine.maxLineLength 330

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0512
