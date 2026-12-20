/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0640
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0640.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0640

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1387), (1, leaf 1388), (3, leaf 1389), (7, leaf 1390), (15, leaf 1391), (31, leaf 1392)],
  branch [(0, leaf 1393), (1, leaf 1394), (3, leaf 1395), (7, leaf 1396), (15, leaf 1397), (31, leaf 1398)],
  branch [(0, leaf 1297), (1, leaf 1298)],
  branch [(0, leaf 1429), (1, leaf 1430)],
  branch [(0, leaf 1436), (1, leaf 1437), (2, leaf 1438), (3, leaf 1439), (7, leaf 1440), (15, leaf 1441), (31, leaf 1417)],
  branch [(0, leaf 1418), (1, leaf 1419)],
  branch [(0, leaf 1420), (1, leaf 1421)],
  branch [(0, leaf 1442), (128, branch [(0, leaf 1077), (1, leaf 1078)]), (129, leaf 1443), (130, leaf 1444), (131, leaf 1445), (132, leaf 1446), (135, leaf 1447), (136, leaf 1448), (143, leaf 1609), (144, leaf 1450), (160, branch [(0, leaf
    1077), (1, leaf 1078)]), (192, branch [(0, leaf 1077), (1, leaf 1078)]), (224, branch [(0, leaf 1077), (1, leaf 1078)])],
  branch [(0, leaf 1465), (1, leaf 1466), (3, leaf 1467), (7, leaf 1468), (15, leaf 1469), (31, leaf 1470)],
  branch [(0, leaf 1471), (1, leaf 1472)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1475), (1, leaf 1458)],
  branch [(0, leaf 1496), (1, leaf 1497)],
  branch [(0, leaf 1498), (1, leaf 1499), (3, leaf 1500), (7, leaf 1501), (15, leaf 1502), (31, leaf 1470)],
  branch [(0, leaf 1471), (1, leaf 1472)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1475), (1, leaf 1458)],
  branch [(0, leaf 1465), (1, leaf 1466), (3, leaf 1467), (7, leaf 1468), (15, leaf 1469), (31, leaf 1470)],
  branch [(0, leaf 1471), (1, leaf 1472)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1475), (1, leaf 1458)],
  branch [(0, leaf 1476), (1, leaf 1477), (3, leaf 1478), (7, leaf 1479), (15, leaf 1480), (31, leaf 1481)],
  branch [(0, leaf 1482), (1, leaf 1483), (3, leaf 1484), (7, leaf 1485), (15, leaf 1486), (31, leaf 1487)],
  branch [(0, leaf 1451), (1, leaf 1452), (3, leaf 1453), (7, leaf 1454), (15, leaf 1455), (31, leaf 1456)],
  branch [(0, leaf 1488), (1, leaf 1489)],
  branch [(0, leaf 1490), (1, leaf 1474)],
  branch [(0, leaf 1457), (1, leaf 1458)],
  branch [(0, leaf 1503), (1, leaf 1504)],
  branch [(0, leaf 1496), (1, leaf 1497)],
  branch [(0, leaf 1505), (1, leaf 1506), (2, leaf 1507), (3, leaf 1508), (7, leaf 1509), (15, leaf 1510), (31, leaf 1470)],
  branch [(0, leaf 1471), (1, leaf 1472)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1475), (1, leaf 1458)],
  branch [(0, leaf 1511), (128, branch [(0, leaf 1075), (1, leaf 1079)]), (129, leaf 1512), (130, leaf 1513), (131, leaf 1610), (132, leaf 1515), (136, leaf 1517), (144, leaf 1518), (160, branch [(0, leaf 1075), (1, leaf 1079)]), (192,
    branch [(0, leaf 1075), (1, leaf 1079)]), (224, branch [(0, leaf 1075), (1, leaf 1079)])],
  branch [(0, leaf 1525), (1, leaf 1526)],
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
  branch [(0, leaf 1531), (128, branch [(0, leaf 1080), (1, leaf 1081)]), (129, leaf 1532), (130, leaf 1533), (131, leaf 1611), (132, leaf 1535), (136, leaf 1537), (144, leaf 1383), (160, branch [(0, leaf 1080), (1, leaf 1081)]), (192,
    branch [(0, leaf 1080), (1, leaf 1081)]), (224, branch [(0, leaf 1080), (1, leaf 1081)])],
  branch [(0, leaf 1612), (1, leaf 1613)],
  branch [(0, leaf 1601), (1, leaf 1602)],
  branch [(0, leaf 1612), (1, leaf 1613)],
  branch [(0, leaf 1614), (128, branch [(0, leaf 1089), (1, leaf 1090)]), (129, leaf 1615), (130, leaf 1616), (131, leaf 1606), (132, leaf 1617), (136, leaf 1618), (144, leaf 1619), (160, branch [(0, leaf 1089), (1, leaf 1090)]), (192,
    branch [(0, leaf 1089), (1, leaf 1090)]), (224, branch [(0, leaf 1089), (1, leaf 1090)])],
  branch [(0, leaf 1568), (1, leaf 1569)],
  branch [(0, leaf 1570), (1, leaf 1571), (3, leaf 1572), (7, leaf 1573), (15, leaf 1620), (31, leaf 1565)],
  branch [(0, leaf 1566), (1, leaf 1567)],
  branch [(0, leaf 1503), (1, leaf 1504)],
  branch [(0, leaf 1568), (1, leaf 1569)],
  branch [(0, leaf 1621), (1, leaf 1578), (3, leaf 1580), (7, leaf 1581), (15, leaf 1622), (47, leaf 1623), (64, leaf 1624), (111, leaf 1625), (239, branch [(0, leaf 1091), (1, leaf 1092)]), (255, leaf 1565)],
  branch [(0, leaf 1566), (1, leaf 1567)],
  branch [(0, leaf 1583), (128, branch [(0, leaf 1086), (1, leaf 1087)]), (129, leaf 1584), (130, leaf 1585), (131, leaf 1610), (132, leaf 1587), (136, leaf 1589), (144, leaf 1590), (160, branch [(0, leaf 1086), (1, leaf 1087)]), (192,
    branch [(0, leaf 1086), (1, leaf 1087)]), (224, branch [(0, leaf 1086), (1, leaf 1087)])],
  branch [(0, leaf 1599), (1, leaf 1600)],
  branch [(0, leaf 1591), (1, leaf 1592)],
  branch [(0, leaf 1593), (1, leaf 1594)],
  branch [(0, leaf 1595), (1, leaf 1596)],
  branch [(0, leaf 1601), (1, leaf 1602)],
  branch [(0, leaf 1599), (1, leaf 1600)],
  branch [(0, leaf 1591), (1, leaf 1592)],
  branch [(0, leaf 1593), (1, leaf 1594)],
  branch [(0, leaf 1595), (1, leaf 1596)],
  branch [(0, leaf 1603), (128, branch [(0, leaf 1080), (1, leaf 1088)]), (129, leaf 1604), (130, leaf 1605), (131, leaf 1611), (132, leaf 1607), (136, leaf 1608), (144, leaf 1518), (160, branch [(0, leaf 1080), (1, leaf 1088)]), (192,
    branch [(0, leaf 1080), (1, leaf 1088)]), (224, branch [(0, leaf 1080), (1, leaf 1088)])],
  branch [(0, leaf 1601), (1, leaf 1602)],
  branch [(0, leaf 1626), (64, branch [(0, leaf 1093), (1, leaf 1094)]), (65, leaf 1627), (66, leaf 1628), (68, leaf 1629), (72, leaf 1630), (80, leaf 1631), (96, branch [(0, leaf 1093), (1, leaf 1095)]), (128, branch [(0, leaf 1096), (1,
    leaf 1097)]), (129, leaf 1632), (130, leaf 1633), (132, leaf 1634), (136, leaf 1635), (144, leaf 1636), (160, branch [(0, leaf 1096), (1, leaf 1095)]), (192, branch [(0, leaf 1098), (64, leaf 1099), (192, branch [(0, leaf 288), (1, leaf
    289)]), (193, leaf 1100), (194, leaf 1101), (195, leaf 1102), (196, leaf 1103), (200, leaf 1104), (208, leaf 1105), (224, branch [(0, leaf 288), (1, leaf 289)]), (448, leaf 1106)]), (193, leaf 1637), (194, leaf 1638), (195, leaf 1611),
    (196, leaf 1639), (200, leaf 1640), (208, leaf 1641), (224, branch [(0, leaf 1098), (64, leaf 1099), (192, branch [(0, leaf 288), (1, leaf 290)]), (193, leaf 1095), (194, leaf 1107), (196, leaf 1108), (200, leaf 1109), (208, leaf 1110),
    (224, branch [(0, leaf 288), (1, leaf 290)]), (448, leaf 1111)])],
  branch [(0, leaf 1642), (1, leaf 1643), (3, leaf 1644), (7, leaf 1645), (15, leaf 1646), (31, leaf 1647)],
  branch [(0, leaf 1648), (1, leaf 1649), (3, leaf 1650), (7, leaf 1651), (15, leaf 1652), (31, leaf 1653)],
  branch [(0, leaf 1654), (1, leaf 1655)],
  branch [(0, leaf 1642), (1, leaf 1643), (3, leaf 1644), (7, leaf 1645), (15, leaf 1646), (31, leaf 1647)],
  branch [(0, leaf 1656), (1, leaf 1657), (3, leaf 1658), (7, leaf 1659), (15, leaf 1660), (31, leaf 1661)],
  branch [(0, leaf 1662), (1, leaf 1663), (3, leaf 1664), (7, leaf 1665), (15, leaf 1666), (31, leaf 1667)],
  branch [(0, leaf 1668), (1, leaf 1669)],
  branch [(0, leaf 1670), (1, leaf 1671)],
  branch [(0, leaf 1672), (1, leaf 1673), (3, leaf 1674), (7, leaf 1675), (15, leaf 1676), (31, leaf 1653)],
  branch [(0, leaf 1654), (1, leaf 1655)],
  branch [(0, leaf 1642), (1, leaf 1643), (3, leaf 1644), (7, leaf 1645), (15, leaf 1646), (31, leaf 1647)],
  branch [(0, leaf 1677), (1, leaf 1678), (3, leaf 1679), (7, leaf 1680), (15, leaf 1681), (31, leaf 1682)],
  branch [(0, leaf 1662), (1, leaf 1683)],
  branch [(0, leaf 1684), (1, leaf 1685)],
  branch [(0, leaf 1686), (1, leaf 1687), (2, leaf 1688), (3, leaf 1689), (7, leaf 1690), (15, leaf 1691), (31, leaf 1653)],
  branch [(0, leaf 1654), (1, leaf 1655)],
  branch [(0, leaf 1692), (128, branch [(0, leaf 1112), (1, leaf 1113)]), (129, leaf 1693), (130, leaf 1694), (131, leaf 1695), (132, leaf 1696), (135, leaf 1697), (136, leaf 1698), (143, leaf 1699), (144, leaf 1700), (160, branch [(0, leaf
    1112), (1, leaf 1113)]), (192, branch [(0, leaf 1112), (1, leaf 1113)]), (224, branch [(0, leaf 1112), (1, leaf 1113)])],
  branch [(0, leaf 1701), (1, leaf 1702), (3, leaf 1703), (7, leaf 1704), (15, leaf 1705), (31, leaf 1706)],
  branch [(0, leaf 1707), (1, leaf 1708)],
  branch [(0, leaf 1709), (1, leaf 1710)],
  branch [(0, leaf 1711), (1, leaf 1712), (3, leaf 1713), (7, leaf 1714), (15, leaf 1715), (31, leaf 1716)],
  branch [(0, leaf 1717), (1, leaf 1718), (3, leaf 1719), (7, leaf 1720), (15, leaf 1721), (31, leaf 1722)],
  branch [(0, leaf 1723), (1, leaf 1724), (3, leaf 1725), (7, leaf 1726), (15, leaf 1727), (31, leaf 1728)],
  branch [(0, leaf 1729), (1, leaf 1730)],
  branch [(0, leaf 1731), (1, leaf 1710)],
  branch [(0, leaf 1729), (1, leaf 1732), (3, leaf 1733), (7, leaf 1734), (15, leaf 1735), (31, leaf 1722)],
  branch [(0, leaf 1736), (1, leaf 1737), (3, leaf 1738), (7, leaf 1739), (15, leaf 1740), (31, leaf 1728)],
  branch [(0, leaf 1741), (1, leaf 1742), (3, leaf 1743), (7, leaf 1744), (15, leaf 1745), (31, leaf 1746)],
  branch [(0, leaf 1731), (1, leaf 1710)],
  branch [(0, leaf 1741), (1, leaf 1747)],
  branch [(0, leaf 1748), (1, leaf 1749)],
  branch [(0, leaf 1750), (1, leaf 1751), (3, leaf 1752), (7, leaf 1753), (15, leaf 1754), (31, leaf 1706)],
  branch [(0, leaf 1707), (1, leaf 1708)],
  branch [(0, leaf 1755), (1, leaf 1730)],
  branch [(0, leaf 1709), (1, leaf 1710)],
  branch [(0, leaf 1711), (1, leaf 1712), (3, leaf 1713), (7, leaf 1714), (15, leaf 1715), (31, leaf 1716)],
  branch [(0, leaf 1723), (1, leaf 1724), (3, leaf 1725), (7, leaf 1726), (15, leaf 1727), (31, leaf 1728)],
  branch [(0, leaf 1729), (1, leaf 1730)],
  branch [(0, leaf 1736), (1, leaf 1710)],
  branch [(0, leaf 1741), (1, leaf 1747)],
  branch [(0, leaf 1756), (1, leaf 1757)],
  branch [(0, leaf 1758), (1, leaf 1759), (2, leaf 1760), (3, leaf 1761), (7, leaf 1762), (15, leaf 1763), (31, leaf 1706)],
  branch [(0, leaf 1707), (1, leaf 1708)],
  branch [(0, leaf 1709), (1, leaf 1710)],
  branch [(0, leaf 1764), (128, branch [(0, leaf 1114), (1, leaf 1115)]), (129, leaf 1765), (130, leaf 1766), (131, leaf 1767), (132, leaf 1768), (136, leaf 1769), (144, leaf 1770), (160, branch [(0, leaf 1114), (1, leaf 1115)]), (192,
    branch [(0, leaf 1114), (1, leaf 1115)]), (224, branch [(0, leaf 1114), (1, leaf 1115)])],
  branch [(0, leaf 1771), (1, leaf 1772)],
  branch [(0, leaf 1773), (1, leaf 1774)],
  branch [(0, leaf 1771), (1, leaf 1772)],
  branch [(0, leaf 1775), (1, leaf 1776)],
  branch [(0, leaf 1777), (1, leaf 1778)],
  branch [(0, leaf 1771), (1, leaf 1772)],
  branch [(0, leaf 1779), (1, leaf 1780)],
  branch [(0, leaf 1771), (1, leaf 1772)],
  branch [(0, leaf 1777), (1, leaf 1778)],
  branch [(0, leaf 1771), (1, leaf 1772)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 640) (leaf 0))

private theorem checked640_644 (i : Nat) (hl : 640 ≤ i) (hh : i < 644) :
    checkRoot i = true :=
  checkBlock_sound (start := 640) (count := 4) rfl i hl hh
private theorem checked644_648 (i : Nat) (hl : 644 ≤ i) (hh : i < 648) :
    checkRoot i = true :=
  checkBlock_sound (start := 644) (count := 4) rfl i hl hh
private theorem checked640_648 (i : Nat) (hl : 640 ≤ i) (hh : i < 648) :
    checkRoot i = true :=
  replay_split checked640_644 checked644_648 i hl hh
private theorem checked648_652 (i : Nat) (hl : 648 ≤ i) (hh : i < 652) :
    checkRoot i = true :=
  checkBlock_sound (start := 648) (count := 4) rfl i hl hh
private theorem checked652_656 (i : Nat) (hl : 652 ≤ i) (hh : i < 656) :
    checkRoot i = true :=
  checkBlock_sound (start := 652) (count := 4) rfl i hl hh
private theorem checked648_656 (i : Nat) (hl : 648 ≤ i) (hh : i < 656) :
    checkRoot i = true :=
  replay_split checked648_652 checked652_656 i hl hh
private theorem checked640_656 (i : Nat) (hl : 640 ≤ i) (hh : i < 656) :
    checkRoot i = true :=
  replay_split checked640_648 checked648_656 i hl hh
private theorem checked656_660 (i : Nat) (hl : 656 ≤ i) (hh : i < 660) :
    checkRoot i = true :=
  checkBlock_sound (start := 656) (count := 4) rfl i hl hh
private theorem checked660_664 (i : Nat) (hl : 660 ≤ i) (hh : i < 664) :
    checkRoot i = true :=
  checkBlock_sound (start := 660) (count := 4) rfl i hl hh
private theorem checked656_664 (i : Nat) (hl : 656 ≤ i) (hh : i < 664) :
    checkRoot i = true :=
  replay_split checked656_660 checked660_664 i hl hh
private theorem checked664_668 (i : Nat) (hl : 664 ≤ i) (hh : i < 668) :
    checkRoot i = true :=
  checkBlock_sound (start := 664) (count := 4) rfl i hl hh
private theorem checked668_672 (i : Nat) (hl : 668 ≤ i) (hh : i < 672) :
    checkRoot i = true :=
  checkBlock_sound (start := 668) (count := 4) rfl i hl hh
private theorem checked664_672 (i : Nat) (hl : 664 ≤ i) (hh : i < 672) :
    checkRoot i = true :=
  replay_split checked664_668 checked668_672 i hl hh
private theorem checked656_672 (i : Nat) (hl : 656 ≤ i) (hh : i < 672) :
    checkRoot i = true :=
  replay_split checked656_664 checked664_672 i hl hh
private theorem checked640_672 (i : Nat) (hl : 640 ≤ i) (hh : i < 672) :
    checkRoot i = true :=
  replay_split checked640_656 checked656_672 i hl hh
private theorem checked672_676 (i : Nat) (hl : 672 ≤ i) (hh : i < 676) :
    checkRoot i = true :=
  checkBlock_sound (start := 672) (count := 4) rfl i hl hh
private theorem checked676_680 (i : Nat) (hl : 676 ≤ i) (hh : i < 680) :
    checkRoot i = true :=
  checkBlock_sound (start := 676) (count := 4) rfl i hl hh
private theorem checked672_680 (i : Nat) (hl : 672 ≤ i) (hh : i < 680) :
    checkRoot i = true :=
  replay_split checked672_676 checked676_680 i hl hh
private theorem checked680_684 (i : Nat) (hl : 680 ≤ i) (hh : i < 684) :
    checkRoot i = true :=
  checkBlock_sound (start := 680) (count := 4) rfl i hl hh
private theorem checked684_688 (i : Nat) (hl : 684 ≤ i) (hh : i < 688) :
    checkRoot i = true :=
  checkBlock_sound (start := 684) (count := 4) rfl i hl hh
private theorem checked680_688 (i : Nat) (hl : 680 ≤ i) (hh : i < 688) :
    checkRoot i = true :=
  replay_split checked680_684 checked684_688 i hl hh
private theorem checked672_688 (i : Nat) (hl : 672 ≤ i) (hh : i < 688) :
    checkRoot i = true :=
  replay_split checked672_680 checked680_688 i hl hh
private theorem checked688_692 (i : Nat) (hl : 688 ≤ i) (hh : i < 692) :
    checkRoot i = true :=
  checkBlock_sound (start := 688) (count := 4) rfl i hl hh
private theorem checked692_696 (i : Nat) (hl : 692 ≤ i) (hh : i < 696) :
    checkRoot i = true :=
  checkBlock_sound (start := 692) (count := 4) rfl i hl hh
private theorem checked688_696 (i : Nat) (hl : 688 ≤ i) (hh : i < 696) :
    checkRoot i = true :=
  replay_split checked688_692 checked692_696 i hl hh
private theorem checked696_700 (i : Nat) (hl : 696 ≤ i) (hh : i < 700) :
    checkRoot i = true :=
  checkBlock_sound (start := 696) (count := 4) rfl i hl hh
private theorem checked700_704 (i : Nat) (hl : 700 ≤ i) (hh : i < 704) :
    checkRoot i = true :=
  checkBlock_sound (start := 700) (count := 4) rfl i hl hh
private theorem checked696_704 (i : Nat) (hl : 696 ≤ i) (hh : i < 704) :
    checkRoot i = true :=
  replay_split checked696_700 checked700_704 i hl hh
private theorem checked688_704 (i : Nat) (hl : 688 ≤ i) (hh : i < 704) :
    checkRoot i = true :=
  replay_split checked688_696 checked696_704 i hl hh
private theorem checked672_704 (i : Nat) (hl : 672 ≤ i) (hh : i < 704) :
    checkRoot i = true :=
  replay_split checked672_688 checked688_704 i hl hh
private theorem checked640_704 (i : Nat) (hl : 640 ≤ i) (hh : i < 704) :
    checkRoot i = true :=
  replay_split checked640_672 checked672_704 i hl hh
private theorem checked704_708 (i : Nat) (hl : 704 ≤ i) (hh : i < 708) :
    checkRoot i = true :=
  checkBlock_sound (start := 704) (count := 4) rfl i hl hh
private theorem checked708_712 (i : Nat) (hl : 708 ≤ i) (hh : i < 712) :
    checkRoot i = true :=
  checkBlock_sound (start := 708) (count := 4) rfl i hl hh
private theorem checked704_712 (i : Nat) (hl : 704 ≤ i) (hh : i < 712) :
    checkRoot i = true :=
  replay_split checked704_708 checked708_712 i hl hh
private theorem checked712_716 (i : Nat) (hl : 712 ≤ i) (hh : i < 716) :
    checkRoot i = true :=
  checkBlock_sound (start := 712) (count := 4) rfl i hl hh
private theorem checked716_720 (i : Nat) (hl : 716 ≤ i) (hh : i < 720) :
    checkRoot i = true :=
  checkBlock_sound (start := 716) (count := 4) rfl i hl hh
private theorem checked712_720 (i : Nat) (hl : 712 ≤ i) (hh : i < 720) :
    checkRoot i = true :=
  replay_split checked712_716 checked716_720 i hl hh
private theorem checked704_720 (i : Nat) (hl : 704 ≤ i) (hh : i < 720) :
    checkRoot i = true :=
  replay_split checked704_712 checked712_720 i hl hh
private theorem checked720_724 (i : Nat) (hl : 720 ≤ i) (hh : i < 724) :
    checkRoot i = true :=
  checkBlock_sound (start := 720) (count := 4) rfl i hl hh
private theorem checked724_728 (i : Nat) (hl : 724 ≤ i) (hh : i < 728) :
    checkRoot i = true :=
  checkBlock_sound (start := 724) (count := 4) rfl i hl hh
private theorem checked720_728 (i : Nat) (hl : 720 ≤ i) (hh : i < 728) :
    checkRoot i = true :=
  replay_split checked720_724 checked724_728 i hl hh
private theorem checked728_732 (i : Nat) (hl : 728 ≤ i) (hh : i < 732) :
    checkRoot i = true :=
  checkBlock_sound (start := 728) (count := 4) rfl i hl hh
private theorem checked732_736 (i : Nat) (hl : 732 ≤ i) (hh : i < 736) :
    checkRoot i = true :=
  checkBlock_sound (start := 732) (count := 4) rfl i hl hh
private theorem checked728_736 (i : Nat) (hl : 728 ≤ i) (hh : i < 736) :
    checkRoot i = true :=
  replay_split checked728_732 checked732_736 i hl hh
private theorem checked720_736 (i : Nat) (hl : 720 ≤ i) (hh : i < 736) :
    checkRoot i = true :=
  replay_split checked720_728 checked728_736 i hl hh
private theorem checked704_736 (i : Nat) (hl : 704 ≤ i) (hh : i < 736) :
    checkRoot i = true :=
  replay_split checked704_720 checked720_736 i hl hh
private theorem checked736_740 (i : Nat) (hl : 736 ≤ i) (hh : i < 740) :
    checkRoot i = true :=
  checkBlock_sound (start := 736) (count := 4) rfl i hl hh
private theorem checked740_744 (i : Nat) (hl : 740 ≤ i) (hh : i < 744) :
    checkRoot i = true :=
  checkBlock_sound (start := 740) (count := 4) rfl i hl hh
private theorem checked736_744 (i : Nat) (hl : 736 ≤ i) (hh : i < 744) :
    checkRoot i = true :=
  replay_split checked736_740 checked740_744 i hl hh
private theorem checked744_748 (i : Nat) (hl : 744 ≤ i) (hh : i < 748) :
    checkRoot i = true :=
  checkBlock_sound (start := 744) (count := 4) rfl i hl hh
private theorem checked748_752 (i : Nat) (hl : 748 ≤ i) (hh : i < 752) :
    checkRoot i = true :=
  checkBlock_sound (start := 748) (count := 4) rfl i hl hh
private theorem checked744_752 (i : Nat) (hl : 744 ≤ i) (hh : i < 752) :
    checkRoot i = true :=
  replay_split checked744_748 checked748_752 i hl hh
private theorem checked736_752 (i : Nat) (hl : 736 ≤ i) (hh : i < 752) :
    checkRoot i = true :=
  replay_split checked736_744 checked744_752 i hl hh
private theorem checked752_756 (i : Nat) (hl : 752 ≤ i) (hh : i < 756) :
    checkRoot i = true :=
  checkBlock_sound (start := 752) (count := 4) rfl i hl hh
private theorem checked756_760 (i : Nat) (hl : 756 ≤ i) (hh : i < 760) :
    checkRoot i = true :=
  checkBlock_sound (start := 756) (count := 4) rfl i hl hh
private theorem checked752_760 (i : Nat) (hl : 752 ≤ i) (hh : i < 760) :
    checkRoot i = true :=
  replay_split checked752_756 checked756_760 i hl hh
private theorem checked760_764 (i : Nat) (hl : 760 ≤ i) (hh : i < 764) :
    checkRoot i = true :=
  checkBlock_sound (start := 760) (count := 4) rfl i hl hh
private theorem checked764_768 (i : Nat) (hl : 764 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  checkBlock_sound (start := 764) (count := 4) rfl i hl hh
private theorem checked760_768 (i : Nat) (hl : 760 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  replay_split checked760_764 checked764_768 i hl hh
private theorem checked752_768 (i : Nat) (hl : 752 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  replay_split checked752_760 checked760_768 i hl hh
private theorem checked736_768 (i : Nat) (hl : 736 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  replay_split checked736_752 checked752_768 i hl hh
private theorem checked704_768 (i : Nat) (hl : 704 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  replay_split checked704_736 checked736_768 i hl hh
private theorem checked640_768 (i : Nat) (hl : 640 ≤ i) (hh : i < 768) :
    checkRoot i = true :=
  replay_split checked640_704 checked704_768 i hl hh

theorem covered (i : Nat) (hl : 640 ≤ i)
    (hh : i < 768) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked640_768 i hl hh)

set_option linter.style.longLine.maxLineLength 329

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0640
