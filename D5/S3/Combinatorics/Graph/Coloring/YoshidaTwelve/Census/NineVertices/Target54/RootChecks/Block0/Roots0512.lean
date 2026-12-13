/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0512
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0512.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0512

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1490), (1, leaf 1491)],
  branch [(0, leaf 1492), (1, leaf 1493)],
  branch [(0, leaf 1494), (1, leaf 1495), (3, leaf 1496), (7, leaf 1497)],
  branch [(0, leaf 1498), (1, leaf 1499)],
  branch [(0, leaf 1490), (1, leaf 1491)],
  branch [(0, leaf 1488), (1, leaf 1489)],
  branch [(0, leaf 1490), (1, leaf 1491)],
  branch [(0, leaf 1492), (1, leaf 1493)],
  branch [(0, leaf 1488), (1, leaf 1489)],
  branch [(0, leaf 1490), (1, leaf 1491)],
  branch [(0, leaf 1492), (1, leaf 1493)],
  branch [(0, leaf 1494), (1, leaf 1495), (3, leaf 1496), (7, leaf 1497)],
  branch [(0, leaf 1490), (1, leaf 1491)],
  branch [(0, leaf 1500), (1, leaf 1501)],
  branch [(0, leaf 1498), (1, leaf 1499)],
  branch [(0, leaf 1490), (1, leaf 1491)],
  branch [(0, leaf 1498), (1, leaf 1499)],
  branch [(0, leaf 1490), (1, leaf 1491)],
  branch [(0, leaf 1488), (1, leaf 1489)],
  branch [(0, leaf 1490), (1, leaf 1491)],
  branch [(0, leaf 1492), (1, leaf 1493)],
  branch [(0, leaf 1502), (1, leaf 1503)],
  branch [(0, leaf 1500), (1, leaf 1501)],
  branch [(0, leaf 1498), (1, leaf 1499)],
  branch [(0, leaf 1490), (1, leaf 1491)],
  branch [(0, leaf 1504), (128, branch [(0, leaf 1032), (1, leaf 1033)]), (129, leaf 1505), (130, leaf 1506), (131, leaf 1507), (132, leaf 1508), (136, leaf 1509), (144, leaf 1510), (160, branch [(0, leaf 1032), (1, leaf 1033)]), (192, branch [(0, leaf 1032), (1, leaf 1033)]), (224, branch [(0, leaf 1032), (1, leaf 1033)])],
  branch [(0, leaf 1132), (1, leaf 1133), (3, leaf 1134), (7, leaf 1135), (15, leaf 1136), (31, leaf 1137)],
  branch [(0, leaf 1138), (1, leaf 1139), (3, leaf 1140), (7, leaf 1141)],
  branch [(0, leaf 1511), (1, leaf 1512), (3, leaf 1513), (7, leaf 1117), (15, leaf 1118), (31, leaf 1119)],
  branch [(0, leaf 1514), (1, leaf 1125), (3, leaf 1126), (7, leaf 1127), (15, leaf 1515), (31, leaf 1129), (63, leaf 1516), (127, leaf 1517), (255, branch [(0, leaf 1034), (1, leaf 1035)])],
  branch [(0, leaf 1120), (1, leaf 1121), (3, leaf 1122), (7, leaf 1518), (15, leaf 1519), (31, leaf 1520)],
  branch [(0, leaf 1148), (1, leaf 1149), (3, leaf 1150), (7, leaf 1151)],
  branch [(0, leaf 1152), (1, leaf 1521), (3, leaf 1154), (7, leaf 1522), (15, leaf 1156), (31, leaf 1137)],
  branch [(0, leaf 1138), (1, leaf 1139), (3, leaf 1140), (7, leaf 1141)],
  branch [(0, leaf 1511), (1, leaf 1512), (3, leaf 1513), (7, leaf 1117), (15, leaf 1118), (31, leaf 1119)],
  branch [(0, leaf 1523), (1, leaf 1143), (3, leaf 1524), (7, leaf 1525), (15, leaf 1146), (31, leaf 1147)],
  branch [(0, leaf 1120), (1, leaf 1121), (3, leaf 1122), (7, leaf 1123)],
  branch [(0, leaf 1157), (1, leaf 1158), (3, leaf 1159), (7, leaf 1160)],
  branch [(0, leaf 1526), (1, leaf 1527), (2, leaf 1528), (3, leaf 1529), (7, leaf 1530), (15, leaf 1531), (31, leaf 1137)],
  branch [(0, leaf 1138), (1, leaf 1139), (3, leaf 1140), (7, leaf 1141)],
  branch [(0, leaf 1167), (128, branch [(0, leaf 1006), (1, leaf 1007), (3, leaf 1008), (7, leaf 1009)]), (129, branch [(0, leaf 1010), (1, leaf 1011), (3, leaf 1036)]), (130, branch [(0, leaf 1006), (1, leaf 1037)]), (131, branch [(0, leaf 1014), (1, leaf 1038)]), (132, leaf 1168), (133, leaf 1169), (135, leaf 1170), (136, leaf
    1171), (137, leaf 1172), (139, leaf 1173), (143, leaf 1174), (144, leaf 1175), (145, leaf 1176), (147, leaf 1177), (160, branch [(0, leaf 1006), (1, leaf 1018)]), (161, branch [(0, leaf 1010), (1, leaf 1019)]), (162, branch [(0, leaf 1006), (1, leaf 1037)]), (163, branch [(0, leaf 1014), (1, leaf 1038)]), (192, branch [(0,
    leaf 1006), (1, leaf 1021)]), (193, branch [(0, leaf 1010), (1, leaf 1022)]), (194, branch [(0, leaf 1006), (1, leaf 1037)]), (195, branch [(0, leaf 1014), (1, leaf 1038)]), (224, branch [(0, leaf 1006), (1, leaf 1018)]), (225, branch [(0, leaf 1010), (1, leaf 1019)]), (226, branch [(0, leaf 1006), (1, leaf 1037)]), (227,
    branch [(0, leaf 1014), (1, leaf 1038)])],
  branch [(0, leaf 1222), (1, leaf 1223), (3, leaf 1224), (7, leaf 1532), (15, leaf 1226), (31, leaf 1533)],
  branch [(0, leaf 1228), (1, leaf 1229)],
  branch [(0, leaf 1230), (1, leaf 1197)],
  branch [(0, leaf 1534), (1, leaf 1535), (3, leaf 1536), (7, leaf 1537), (15, leaf 1188), (31, leaf 1189)],
  branch [(0, leaf 1538), (1, leaf 1232), (3, leaf 1539), (7, leaf 1540), (15, leaf 1235), (31, leaf 1541)],
  branch [(0, leaf 1542), (1, leaf 1543), (3, leaf 1239), (7, leaf 1544), (15, leaf 1241), (31, leaf 1545)],
  branch [(0, leaf 1546), (1, leaf 1547), (3, leaf 1548), (7, leaf 1549), (15, leaf 1194), (31, leaf 1550)],
  branch [(0, leaf 1210), (1, leaf 1243)],
  branch [(0, leaf 1551), (1, leaf 1245)],
  branch [(0, leaf 1246), (1, leaf 1247), (3, leaf 1248), (7, leaf 1249), (15, leaf 1552), (31, leaf 1251)],
  branch [(0, leaf 1178), (1, leaf 1179), (3, leaf 1180), (7, leaf 1181), (15, leaf 1553), (31, leaf 1183)],
  branch [(0, leaf 1210), (1, leaf 1211), (3, leaf 1212), (7, leaf 1213), (15, leaf 1214), (31, leaf 1545)],
  branch [(0, leaf 1196), (1, leaf 1215), (3, leaf 1554), (7, leaf 1217), (15, leaf 1218), (31, leaf 1550)],
  branch [(0, leaf 1551), (1, leaf 1253)],
  branch [(0, leaf 1254), (1, leaf 1255)],
  branch [(0, leaf 1555), (1, leaf 1556), (3, leaf 1557), (7, leaf 1558), (15, leaf 1260), (31, leaf 1533)],
  branch [(0, leaf 1228), (1, leaf 1229)],
  branch [(0, leaf 1261), (1, leaf 1243)],
  branch [(0, leaf 1230), (1, leaf 1197)],
  branch [(0, leaf 1534), (1, leaf 1535), (3, leaf 1536), (7, leaf 1537), (15, leaf 1188), (31, leaf 1189)],
  branch [(0, leaf 1538), (1, leaf 1232), (3, leaf 1539), (7, leaf 1540), (15, leaf 1235), (31, leaf 1541)],
  branch [(0, leaf 1546), (1, leaf 1547), (3, leaf 1548), (7, leaf 1549), (15, leaf 1194), (31, leaf 1550)],
  branch [(0, leaf 1210), (1, leaf 1243)],
  branch [(0, leaf 1196), (1, leaf 1197)],
  branch [(0, leaf 1262), (1, leaf 1263)],
  branch [(0, leaf 1559), (1, leaf 1560), (2, leaf 1561), (3, leaf 1562), (7, leaf 1563), (15, leaf 1564), (31, leaf 1533)],
  branch [(0, leaf 1228), (1, leaf 1229)],
  branch [(0, leaf 1230), (1, leaf 1197)],
  branch [(0, leaf 1270), (128, branch [(0, leaf 1024), (1, leaf 1025)]), (129, leaf 1271), (130, leaf 1272), (131, leaf 1273), (132, leaf 1274), (135, leaf 1275), (136, leaf 1565), (143, leaf 1277), (144, leaf 1566), (160, branch [(0, leaf 1024), (1, leaf 1025)]), (192, branch [(0, leaf 1024), (1, leaf 1025)]), (224, branch
    [(0, leaf 1024), (1, leaf 1025)])],
  branch [(0, leaf 1567), (1, leaf 1568), (3, leaf 1317), (7, leaf 1318), (15, leaf 1319), (31, leaf 1569)],
  branch [(0, leaf 1321), (1, leaf 1570)],
  branch [(0, leaf 1571), (1, leaf 1572), (3, leaf 1287), (7, leaf 1573), (15, leaf 1289), (31, leaf 1574)],
  branch [(0, leaf 1575), (1, leaf 1576), (3, leaf 1325), (7, leaf 1577), (15, leaf 1327), (31, leaf 1578)],
  branch [(0, leaf 1279), (1, leaf 1579)],
  branch [(0, leaf 1580), (1, leaf 1581)],
  branch [(0, leaf 1300), (1, leaf 1582)],
  branch [(0, leaf 1332), (1, leaf 1583)],
  branch [(0, leaf 1584), (1, leaf 1585), (3, leaf 1336), (7, leaf 1586), (15, leaf 1338), (31, leaf 1569)],
  branch [(0, leaf 1321), (1, leaf 1570)],
  branch [(0, leaf 1339), (1, leaf 1581)],
  branch [(0, leaf 1571), (1, leaf 1572), (3, leaf 1287), (7, leaf 1573), (15, leaf 1289), (31, leaf 1574)],
  branch [(0, leaf 1279), (1, leaf 1579)],
  branch [(0, leaf 1580), (1, leaf 1581)],
  branch [(0, leaf 1341), (1, leaf 1587)],
  branch [(0, leaf 1588), (1, leaf 1589), (2, leaf 1590), (3, leaf 1591), (7, leaf 1592), (15, leaf 1593), (31, leaf 1569)],
  branch [(0, leaf 1321), (1, leaf 1570)],
  branch [(0, leaf 1349), (128, branch [(0, leaf 1026), (1, leaf 1039)]), (129, leaf 1594), (130, leaf 1595), (131, leaf 1596), (132, leaf 1597), (136, leaf 1598), (144, leaf 1599), (160, branch [(0, leaf 1026), (1, leaf 1039)]), (192, branch [(0, leaf 1026), (1, leaf 1039)]), (224, branch [(0, leaf 1026), (1, leaf 1039)])],
  branch [(0, leaf 1600), (1, leaf 1601), (3, leaf 1602), (7, leaf 1603), (15, leaf 1604), (31, leaf 1605)],
  branch [(0, leaf 1606), (1, leaf 1607)],
  branch [(0, leaf 1608), (1, leaf 1609)],
  branch [(0, leaf 1610), (1, leaf 1611), (3, leaf 1612), (7, leaf 1613), (15, leaf 1614), (31, leaf 1605)],
  branch [(0, leaf 1606), (1, leaf 1607)],
  branch [(0, leaf 1615), (1, leaf 1616)],
  branch [(0, leaf 1600), (1, leaf 1601), (3, leaf 1602), (7, leaf 1603), (15, leaf 1604), (31, leaf 1605)],
  branch [(0, leaf 1606), (1, leaf 1607)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1608), (1, leaf 1609)],
  branch [(0, leaf 1617), (1, leaf 1618), (2, leaf 1619), (3, leaf 1620), (7, leaf 1621), (15, leaf 1622), (31, leaf 1605)],
  branch [(0, leaf 1606), (1, leaf 1607)],
  branch [(0, leaf 1615), (1, leaf 1616)],
  branch [(0, leaf 1623), (128, branch [(0, leaf 1040), (1, leaf 1041)]), (129, leaf 1624), (130, leaf 1625), (131, leaf 1484), (132, leaf 1626), (136, leaf 1627), (144, leaf 1628), (160, branch [(0, leaf 1040), (1, leaf 1041)]), (192, branch [(0, leaf 1040), (1, leaf 1041)]), (224, branch [(0, leaf 1040), (1, leaf 1041)])],
  branch [(0, leaf 1629), (1, leaf 1630)],
  branch [(0, leaf 1631), (1, leaf 1632)],
  branch [(0, leaf 1633), (1, leaf 1634)],
  branch [(0, leaf 1635), (1, leaf 1636)],
  branch [(0, leaf 1637), (1, leaf 1638)],
  branch [(0, leaf 1629), (1, leaf 1630)],
  branch [(0, leaf 1631), (1, leaf 1632)],
  branch [(0, leaf 1633), (1, leaf 1634)],
  branch [(0, leaf 1629), (1, leaf 1630)],
  branch [(0, leaf 1631), (1, leaf 1632)],
  branch [(0, leaf 1633), (1, leaf 1634)],
  branch [(0, leaf 1635), (1, leaf 1636)],
  branch [(0, leaf 1502), (1, leaf 1638)],
  branch [(0, leaf 1637), (1, leaf 1638)],
  branch [(0, leaf 1629), (1, leaf 1630)],
  branch [(0, leaf 1631), (1, leaf 1632)],
  branch [(0, leaf 1633), (1, leaf 1634)],
  branch [(0, leaf 1639), (128, branch [(0, leaf 1032), (1, leaf 1042)]), (129, leaf 1638), (130, leaf 1640), (132, leaf 1641), (136, leaf 1642), (144, leaf 1643), (160, branch [(0, leaf 1032), (1, leaf 1042)]), (192, branch [(0, leaf 1032), (1, leaf 1042)]), (224, branch [(0, leaf 1032), (1, leaf 1042)])],
  branch [(0, leaf 1382), (1, leaf 1383), (3, leaf 1384), (7, leaf 1385), (15, leaf 1386), (31, leaf 1387)],
  branch [(0, leaf 1388), (1, leaf 1389)],
  branch [(0, leaf 1400), (1, leaf 1401)],
  branch [(0, leaf 1402), (1, leaf 1403), (3, leaf 1404), (7, leaf 1405), (15, leaf 1406), (31, leaf 1387)],
  branch [(0, leaf 1388), (1, leaf 1389)],
  branch [(0, leaf 1390), (1, leaf 1391)],
  branch [(0, leaf 1382), (1, leaf 1383), (3, leaf 1384), (7, leaf 1385), (15, leaf 1386), (31, leaf 1387)],
  branch [(0, leaf 1388), (1, leaf 1389)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 512 ≤ i)
    (hh : i < 640) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked512_640 i hl hh)

set_option linter.style.longLine.maxLineLength 330

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0512
