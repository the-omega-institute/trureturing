/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0640
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0640.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0640

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1357), (1, leaf 1358), (3, leaf 1359), (7, leaf 1360), (15, leaf 1361), (31, leaf 1362)],
  branch [(0, leaf 1363), (1, leaf 1364), (3, leaf 1365), (7, leaf 1366), (15, leaf 1367), (31, leaf 1368)],
  branch [(0, leaf 1262), (1, leaf 1263)],
  branch [(0, leaf 1400), (1, leaf 1401)],
  branch [(0, leaf 1407), (1, leaf 1644), (2, leaf 1645), (3, leaf 1646), (7, leaf 1647), (15, leaf 1648), (31, leaf 1387)],
  branch [(0, leaf 1388), (1, leaf 1389)],
  branch [(0, leaf 1390), (1, leaf 1391)],
  branch [(0, leaf 1413), (128, branch [(0, leaf 1028), (1, leaf 1029)]), (129, leaf 1414), (130, leaf 1415), (131, leaf 1416), (132, leaf 1417), (135, leaf 1418), (136, leaf 1419), (143, leaf 1649), (144, leaf 1420), (160, branch [(0, leaf 1028), (1, leaf 1029)]), (192, branch [(0, leaf 1028), (1, leaf 1029)]), (224, branch
    [(0, leaf 1028), (1, leaf 1029)])],
  branch [(0, leaf 1435), (1, leaf 1436), (3, leaf 1437), (7, leaf 1438), (15, leaf 1439), (31, leaf 1440)],
  branch [(0, leaf 1441), (1, leaf 1442)],
  branch [(0, leaf 1443), (1, leaf 1444)],
  branch [(0, leaf 1445), (1, leaf 1428)],
  branch [(0, leaf 1466), (1, leaf 1467)],
  branch [(0, leaf 1468), (1, leaf 1469), (3, leaf 1470), (7, leaf 1471), (15, leaf 1472), (31, leaf 1440)],
  branch [(0, leaf 1441), (1, leaf 1442)],
  branch [(0, leaf 1443), (1, leaf 1444)],
  branch [(0, leaf 1445), (1, leaf 1428)],
  branch [(0, leaf 1435), (1, leaf 1436), (3, leaf 1437), (7, leaf 1438), (15, leaf 1439), (31, leaf 1440)],
  branch [(0, leaf 1441), (1, leaf 1442)],
  branch [(0, leaf 1443), (1, leaf 1444)],
  branch [(0, leaf 1445), (1, leaf 1428)],
  branch [(0, leaf 1446), (1, leaf 1447), (3, leaf 1448), (7, leaf 1449), (15, leaf 1450), (31, leaf 1451)],
  branch [(0, leaf 1452), (1, leaf 1453), (3, leaf 1454), (7, leaf 1455), (15, leaf 1456), (31, leaf 1457)],
  branch [(0, leaf 1421), (1, leaf 1422), (3, leaf 1423), (7, leaf 1424), (15, leaf 1425), (31, leaf 1426)],
  branch [(0, leaf 1458), (1, leaf 1459)],
  branch [(0, leaf 1460), (1, leaf 1444)],
  branch [(0, leaf 1427), (1, leaf 1428)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1466), (1, leaf 1467)],
  branch [(0, leaf 1475), (1, leaf 1650), (2, leaf 1651), (3, leaf 1652), (7, leaf 1653), (15, leaf 1654), (31, leaf 1440)],
  branch [(0, leaf 1441), (1, leaf 1442)],
  branch [(0, leaf 1443), (1, leaf 1444)],
  branch [(0, leaf 1445), (1, leaf 1428)],
  branch [(0, leaf 1481), (128, branch [(0, leaf 1030), (1, leaf 1031)]), (129, leaf 1482), (130, leaf 1483), (131, leaf 1655), (132, leaf 1485), (136, leaf 1486), (144, leaf 1487), (160, branch [(0, leaf 1030), (1, leaf 1031)]), (192, branch [(0, leaf 1030), (1, leaf 1031)]), (224, branch [(0, leaf 1030), (1, leaf 1031)])],
  branch [(0, leaf 1498), (1, leaf 1499)],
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
  branch [(0, leaf 1504), (128, branch [(0, leaf 1032), (1, leaf 1033)]), (129, leaf 1505), (130, leaf 1506), (131, leaf 1656), (132, leaf 1508), (136, leaf 1509), (144, leaf 1510), (160, branch [(0, leaf 1032), (1, leaf 1033)]), (192, branch [(0, leaf 1032), (1, leaf 1033)]), (224, branch [(0, leaf 1032), (1, leaf 1033)])],
  branch [(0, leaf 1657), (1, leaf 1638)],
  branch [(0, leaf 1502), (1, leaf 1638)],
  branch [(0, leaf 1657), (1, leaf 1638)],
  branch [(0, leaf 1658), (128, branch [(0, leaf 1043), (1, leaf 1042)]), (129, leaf 1638), (130, leaf 1640), (132, leaf 1641), (136, leaf 1642), (144, leaf 1643), (160, branch [(0, leaf 1043), (1, leaf 1042)]), (192, branch [(0, leaf 1043), (1, leaf 1042)]), (224, branch [(0, leaf 1043), (1, leaf 1042)])],
  branch [(0, leaf 1608), (1, leaf 1609)],
  branch [(0, leaf 1610), (1, leaf 1611), (3, leaf 1612), (7, leaf 1613), (15, leaf 1659), (31, leaf 1605)],
  branch [(0, leaf 1660), (1, leaf 1607)],
  branch [(0, leaf 1473), (1, leaf 1474)],
  branch [(0, leaf 1608), (1, leaf 1609)],
  branch [(0, leaf 1661), (1, leaf 1662), (3, leaf 1663), (7, leaf 1664), (15, leaf 1665), (47, leaf 1666), (64, leaf 1667), (111, leaf 1668), (239, branch [(0, leaf 1044), (1, leaf 1045)]), (255, leaf 1605)],
  branch [(0, leaf 1660), (1, leaf 1607)],
  branch [(0, leaf 1669), (128, branch [(0, leaf 1040), (1, leaf 1041)]), (129, leaf 1624), (130, leaf 1625), (131, leaf 1655), (132, leaf 1626), (136, leaf 1627), (144, leaf 1628), (160, branch [(0, leaf 1040), (1, leaf 1041)]), (192, branch [(0, leaf 1040), (1, leaf 1041)]), (224, branch [(0, leaf 1040), (1, leaf 1041)])],
  branch [(0, leaf 1637), (1, leaf 1638)],
  branch [(0, leaf 1629), (1, leaf 1630)],
  branch [(0, leaf 1631), (1, leaf 1632)],
  branch [(0, leaf 1633), (1, leaf 1634)],
  branch [(0, leaf 1502), (1, leaf 1638)],
  branch [(0, leaf 1637), (1, leaf 1638)],
  branch [(0, leaf 1629), (1, leaf 1630)],
  branch [(0, leaf 1631), (1, leaf 1632)],
  branch [(0, leaf 1633), (1, leaf 1634)],
  branch [(0, leaf 1639), (128, branch [(0, leaf 1032), (1, leaf 1042)]), (129, leaf 1638), (130, leaf 1640), (132, leaf 1641), (136, leaf 1642), (144, leaf 1643), (160, branch [(0, leaf 1032), (1, leaf 1042)]), (192, branch [(0, leaf 1032), (1, leaf 1042)]), (224, branch [(0, leaf 1032), (1, leaf 1042)])],
  branch [(0, leaf 1502), (1, leaf 1638)],
  branch [(0, leaf 1670), (1, leaf 1638), (64, branch [(0, leaf 1046), (1, leaf 1042)]), (66, leaf 1640), (68, leaf 1641), (72, leaf 1642), (80, leaf 1643), (96, branch [(0, leaf 1046), (1, leaf 1042)]), (128, branch [(0, leaf 1047), (1, leaf 1042)]), (160, branch [(0, leaf 1047), (1, leaf 1042)]), (192, branch [(0, leaf 1048),
    (64, leaf 1049), (192, branch [(0, leaf 270), (1, leaf 271)]), (193, leaf 1042), (194, leaf 1050), (196, leaf 1051), (200, leaf 1052), (208, leaf 1053), (224, branch [(0, leaf 270), (1, leaf 271)]), (448, leaf 1054)]), (224, branch [(0, leaf 1048), (64, leaf 1049), (192, branch [(0, leaf 270), (1, leaf 271)]), (193, leaf
    1042), (194, leaf 1050), (196, leaf 1051), (200, leaf 1052), (208, leaf 1053), (224, branch [(0, leaf 270), (1, leaf 271)]), (448, leaf 1054)])],
  branch [(0, leaf 1671), (1, leaf 1672), (3, leaf 1673), (7, leaf 1674), (15, leaf 1675), (31, leaf 1676)],
  branch [(0, leaf 1677), (1, leaf 1678), (3, leaf 1679), (7, leaf 1680), (15, leaf 1681), (31, leaf 1682)],
  branch [(0, leaf 1683), (1, leaf 1684)],
  branch [(0, leaf 1671), (1, leaf 1672), (3, leaf 1673), (7, leaf 1674), (15, leaf 1675), (31, leaf 1676)],
  branch [(0, leaf 1685), (1, leaf 1686), (3, leaf 1687), (7, leaf 1688), (15, leaf 1689), (31, leaf 1690)],
  branch [(0, leaf 1691), (1, leaf 1692), (3, leaf 1693), (7, leaf 1694), (15, leaf 1695), (31, leaf 1696)],
  branch [(0, leaf 1697), (1, leaf 1698)],
  branch [(0, leaf 1699), (1, leaf 1700)],
  branch [(0, leaf 1701), (1, leaf 1702), (3, leaf 1703), (7, leaf 1704), (15, leaf 1705), (31, leaf 1682)],
  branch [(0, leaf 1683), (1, leaf 1684)],
  branch [(0, leaf 1671), (1, leaf 1672), (3, leaf 1673), (7, leaf 1674), (15, leaf 1675), (31, leaf 1676)],
  branch [(0, leaf 1706), (1, leaf 1707), (3, leaf 1708), (7, leaf 1709), (15, leaf 1710), (31, leaf 1711)],
  branch [(0, leaf 1691), (1, leaf 1712)],
  branch [(0, leaf 1713), (1, leaf 1714)],
  branch [(0, leaf 1715), (1, leaf 1716), (2, leaf 1717), (3, leaf 1718), (7, leaf 1719), (15, leaf 1720), (31, leaf 1682)],
  branch [(0, leaf 1683), (1, leaf 1684)],
  branch [(0, leaf 1721), (128, branch [(0, leaf 1055), (1, leaf 1056)]), (129, leaf 1722), (130, leaf 1723), (131, leaf 1724), (132, leaf 1725), (135, leaf 1726), (136, leaf 1727), (143, leaf 1728), (144, leaf 1729), (160, branch [(0, leaf 1055), (1, leaf 1056)]), (192, branch [(0, leaf 1055), (1, leaf 1056)]), (224, branch
    [(0, leaf 1055), (1, leaf 1056)])],
  branch [(0, leaf 1730), (1, leaf 1731), (3, leaf 1732), (7, leaf 1733), (15, leaf 1734), (31, leaf 1735)],
  branch [(0, leaf 1736), (1, leaf 1737)],
  branch [(0, leaf 1738), (1, leaf 1739)],
  branch [(0, leaf 1740), (1, leaf 1741), (3, leaf 1742), (7, leaf 1743), (15, leaf 1744), (31, leaf 1745)],
  branch [(0, leaf 1746), (1, leaf 1747), (3, leaf 1748), (7, leaf 1749), (15, leaf 1750), (31, leaf 1751)],
  branch [(0, leaf 1752), (1, leaf 1753), (3, leaf 1754), (7, leaf 1755), (15, leaf 1756), (31, leaf 1757)],
  branch [(0, leaf 1758), (1, leaf 1759)],
  branch [(0, leaf 1760), (1, leaf 1739)],
  branch [(0, leaf 1758), (1, leaf 1761), (3, leaf 1762), (7, leaf 1763), (15, leaf 1764), (31, leaf 1751)],
  branch [(0, leaf 1765), (1, leaf 1766), (3, leaf 1767), (7, leaf 1768), (15, leaf 1769), (31, leaf 1757)],
  branch [(0, leaf 1770), (1, leaf 1771), (3, leaf 1772), (7, leaf 1773), (15, leaf 1774), (31, leaf 1775)],
  branch [(0, leaf 1760), (1, leaf 1739)],
  branch [(0, leaf 1770), (1, leaf 1776)],
  branch [(0, leaf 1777), (1, leaf 1778)],
  branch [(0, leaf 1779), (1, leaf 1780), (3, leaf 1781), (7, leaf 1782), (15, leaf 1783), (31, leaf 1735)],
  branch [(0, leaf 1736), (1, leaf 1737)],
  branch [(0, leaf 1784), (1, leaf 1759)],
  branch [(0, leaf 1738), (1, leaf 1739)],
  branch [(0, leaf 1740), (1, leaf 1741), (3, leaf 1742), (7, leaf 1743), (15, leaf 1744), (31, leaf 1745)],
  branch [(0, leaf 1752), (1, leaf 1753), (3, leaf 1754), (7, leaf 1755), (15, leaf 1756), (31, leaf 1757)],
  branch [(0, leaf 1758), (1, leaf 1759)],
  branch [(0, leaf 1765), (1, leaf 1739)],
  branch [(0, leaf 1770), (1, leaf 1776)],
  branch [(0, leaf 1785), (1, leaf 1786)],
  branch [(0, leaf 1787), (1, leaf 1788), (2, leaf 1789), (3, leaf 1790), (7, leaf 1791), (15, leaf 1792), (31, leaf 1735)],
  branch [(0, leaf 1736), (1, leaf 1737)],
  branch [(0, leaf 1738), (1, leaf 1739)],
  branch [(0, leaf 1793), (128, branch [(0, leaf 1057), (1, leaf 1058)]), (129, leaf 1794), (130, leaf 1795), (131, leaf 1796), (132, leaf 1797), (136, leaf 1798), (144, leaf 1799), (160, branch [(0, leaf 1057), (1, leaf 1058)]), (192, branch [(0, leaf 1057), (1, leaf 1058)]), (224, branch [(0, leaf 1057), (1, leaf 1058)])],
  branch [(0, leaf 1800), (1, leaf 1801)],
  branch [(0, leaf 1802), (1, leaf 1803)],
  branch [(0, leaf 1800), (1, leaf 1801)],
  branch [(0, leaf 1804), (1, leaf 1805)],
  branch [(0, leaf 1806), (1, leaf 1807)],
  branch [(0, leaf 1800), (1, leaf 1801)],
  branch [(0, leaf 1808), (1, leaf 1809)],
  branch [(0, leaf 1800), (1, leaf 1801)],
  branch [(0, leaf 1806), (1, leaf 1807)],
  branch [(0, leaf 1800), (1, leaf 1801)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 640 ≤ i)
    (hh : i < 768) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked640_768 i hl hh)

set_option linter.style.longLine.maxLineLength 329

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0640
