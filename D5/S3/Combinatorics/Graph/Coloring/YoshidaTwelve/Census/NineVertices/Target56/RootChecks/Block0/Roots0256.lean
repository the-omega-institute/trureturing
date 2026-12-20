/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0256
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0256.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0256

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1519), (1, leaf 1520), (2, leaf 1521), (3, leaf 1522), (5, leaf 1523)],
  branch [(0, leaf 1524), (1, leaf 1525), (2, leaf 1526), (3, leaf 1512), (5, leaf 1527)],
  branch [(0, leaf 1517), (1, leaf 1528), (2, leaf 1518), (3, leaf 1529), (5, leaf 1530), (7, leaf 1531),
    (15, leaf 1532), (47, leaf 1533), (111, leaf 1534), (239, branch [(0, leaf 1961), (1, leaf 1962)]),
    (255, leaf 1504)],
  branch [(0, leaf 1535), (1, leaf 1536), (2, leaf 1537), (3, leaf 1507), (5, leaf 1538)],
  branch [(0, leaf 1539), (1, leaf 1540), (3, leaf 1541), (7, leaf 1542), (15, leaf 1543), (31, leaf
    1544), (63, leaf 1545), (127, leaf 1546), (128, branch [(0, leaf 1963), (1, leaf 1964), (3, leaf
    1965)]), (129, branch [(0, leaf 1966), (1, leaf 1967), (3, leaf 1968)]), (132, leaf 1547), (133, leaf
    1548), (136, leaf 1549), (137, leaf 1550), (144, leaf 1551), (145, leaf 1552), (160, branch [(0, leaf
    1963), (1, leaf 1969)]), (161, branch [(0, leaf 1966), (1, leaf 1970)]), (192, branch [(0, leaf 1963),
    (1, leaf 1964), (3, leaf 1965)]), (193, branch [(0, leaf 1966), (1, leaf 1967), (3, leaf 1968)]),
    (224, branch [(0, leaf 1963), (1, leaf 1969)]), (225, branch [(0, leaf 1966), (1, leaf 1970)]), (255,
    leaf 1553)],
  branch [(0, leaf 1554), (1, leaf 986), (3, leaf 1555), (7, leaf 988), (15, leaf 1556), (31, leaf 990)],
  branch [(0, leaf 991), (1, leaf 992), (3, leaf 993), (7, leaf 994), (15, leaf 995)],
  branch [(0, leaf 996), (1, leaf 997), (3, leaf 998), (7, leaf 999), (15, leaf 961)],
  branch [(0, leaf 943), (1, leaf 1557), (3, leaf 1558), (7, leaf 1559), (15, leaf 1560), (31, leaf 1001),
    (63, leaf 1002), (127, leaf 950), (255, branch [(0, leaf 1743), (1, leaf 1971)])],
  branch [(0, leaf 1019), (1, leaf 1561), (3, leaf 1562), (7, leaf 1022), (15, leaf 1563), (31, leaf
    1008)],
  branch [(0, leaf 962), (1, leaf 1564), (3, leaf 1565), (7, leaf 1566), (15, leaf 1567), (31, leaf 967),
    (47, leaf 1568), (63, leaf 968), (111, leaf 1569), (127, leaf 969), (239, leaf 1570), (255, branch
    [(0, leaf 1745), (1, leaf 1972), (3, leaf 1973), (7, leaf 1974)])],
  branch [(0, leaf 1571), (1, leaf 1572), (2, leaf 1573), (3, leaf 1574), (6, leaf 1575), (7, leaf 1576),
    (15, leaf 1577), (31, leaf 982), (38, leaf 1578), (39, leaf 1579), (63, leaf 983), (102, leaf 1580),
    (103, leaf 1581), (127, leaf 984), (230, leaf 1582), (231, leaf 1583), (255, branch [(0, leaf 1975),
    (1, leaf 1976)])],
  branch [(0, leaf 1009), (1, leaf 1010), (3, leaf 1011), (7, leaf 1012), (15, leaf 1013)],
  branch [(0, leaf 1014), (1, leaf 1015), (3, leaf 1016), (7, leaf 1584), (15, leaf 1018), (31, leaf
    990)],
  branch [(0, leaf 1019), (1, leaf 1020), (3, leaf 1021), (7, leaf 1022), (15, leaf 995)],
  branch [(0, leaf 1554), (1, leaf 986), (3, leaf 1555), (7, leaf 988), (15, leaf 1556), (31, leaf 990)],
  branch [(0, leaf 991), (1, leaf 992), (3, leaf 993), (7, leaf 994), (15, leaf 995)],
  branch [(0, leaf 996), (1, leaf 997), (3, leaf 998), (7, leaf 999), (15, leaf 961)],
  branch [(0, leaf 943), (1, leaf 1585), (3, leaf 1586), (5, leaf 1587), (7, leaf 1588), (11, leaf 1589),
    (15, leaf 1590), (31, leaf 1028), (37, leaf 1591), (39, leaf 1592), (63, leaf 1029), (101, leaf 1593),
    (103, leaf 1594), (127, leaf 950), (229, leaf 1595), (231, leaf 1596), (255, branch [(0, leaf 1743),
    (1, leaf 1971)])],
  branch [(0, leaf 1596), (8, leaf 1571), (9, leaf 1561), (10, leaf 1573), (11, leaf 1562), (14, leaf
    1597), (15, leaf 1598), (31, leaf 1008)],
  branch [(0, leaf 1030), (1, leaf 1031), (2, leaf 1032), (3, leaf 1033), (5, leaf 1034), (6, leaf 1035),
    (7, leaf 1036), (11, leaf 1037), (15, leaf 1038)],
  branch [(0, leaf 1039), (1, leaf 1040), (2, leaf 1599), (3, leaf 1042), (5, leaf 1043), (6, leaf 1044),
    (7, leaf 1045), (11, leaf 1046), (15, leaf 1013)],
  branch [(0, leaf 1047), (1, leaf 1600), (2, leaf 1049), (3, leaf 1601), (5, leaf 1051), (6, leaf 1052),
    (7, leaf 1053), (15, leaf 1055), (35, leaf 1602), (47, leaf 1056), (99, leaf 1603), (111, leaf 1057),
    (227, leaf 1604), (239, branch [(0, leaf 1754), (1, leaf 1977)]), (255, leaf 990)],
  branch [(0, leaf 1571), (1, leaf 1605), (2, leaf 1573), (3, leaf 1606), (5, leaf 1607), (6, leaf 1597),
    (7, leaf 1608), (11, leaf 1609), (13, leaf 995)],
  branch [(0, leaf 1610), (1, leaf 1059), (3, leaf 1060), (7, leaf 1061), (128, branch [(0, leaf 1756),
    (1, leaf 1757), (3, leaf 1758), (7, leaf 1759), (15, leaf 1760)]), (129, branch [(0, leaf 1761), (1,
    leaf 1978), (3, leaf 1979), (7, leaf 1980)]), (130, branch [(0, leaf 1765), (1, leaf 1766), (3, leaf
    1767), (7, leaf 1768)]), (131, branch [(0, leaf 1769), (1, leaf 1981), (3, leaf 1982), (7, leaf
    1983)]), (132, branch [(0, leaf 1756), (1, leaf 1984)]), (133, branch [(0, leaf 1774), (1, leaf
    1985)]), (134, branch [(0, leaf 1776), (1, leaf 1984)]), (135, branch [(0, leaf 1777), (1, leaf
    1986)]), (136, branch [(0, leaf 1756), (1, leaf 1987)]), (137, branch [(0, leaf 1761), (1, leaf
    1988)]), (138, branch [(0, leaf 1765), (1, leaf 1987)]), (139, branch [(0, leaf 1781), (1, leaf
    1989)]), (140, leaf 1062), (141, leaf 1063), (143, leaf 1064), (144, branch [(0, leaf 1756), (1, leaf
    1990)]), (145, branch [(0, leaf 1761), (1, leaf 1991)]), (146, branch [(0, leaf 1765), (1, leaf
    1990)]), (147, branch [(0, leaf 1769), (1, leaf 1992)]), (148, leaf 1065), (149, leaf 1066), (151,
    leaf 1067), (152, leaf 1068), (153, leaf 1069), (155, leaf 1070), (159, leaf 1071), (160, branch [(0,
    leaf 1756), (1, leaf 1757), (3, leaf 1758), (7, leaf 1786)]), (161, branch [(0, leaf 1761), (1, leaf
    1978), (3, leaf 1979), (7, leaf 1980)]), (162, branch [(0, leaf 1765), (1, leaf 1766), (3, leaf 1767),
    (7, leaf 1768)]), (163, branch [(0, leaf 1769), (1, leaf 1981), (3, leaf 1982), (7, leaf 1983)]),
    (164, branch [(0, leaf 1756), (1, leaf 1984)]), (165, branch [(0, leaf 1774), (1, leaf 1985)]), (166,
    branch [(0, leaf 1776), (1, leaf 1984)]), (167, branch [(0, leaf 1777), (1, leaf 1986)]), (168, branch
    [(0, leaf 1756), (1, leaf 1987)]), (169, branch [(0, leaf 1761), (1, leaf 1988)]), (170, branch [(0,
    leaf 1765), (1, leaf 1987)]), (171, branch [(0, leaf 1781), (1, leaf 1989)]), (176, branch [(0, leaf
    1756), (1, leaf 1990)]), (177, branch [(0, leaf 1761), (1, leaf 1991)]), (178, branch [(0, leaf 1765),
    (1, leaf 1990)]), (179, branch [(0, leaf 1769), (1, leaf 1992)]), (191, leaf 1072), (192, branch [(0,
    leaf 1756), (1, leaf 1757), (3, leaf 1758), (7, leaf 1787)]), (193, branch [(0, leaf 1761), (1, leaf
    1978), (3, leaf 1979), (7, leaf 1980)]), (194, branch [(0, leaf 1765), (1, leaf 1766), (3, leaf 1767),
    (7, leaf 1768)]), (195, branch [(0, leaf 1769), (1, leaf 1981), (3, leaf 1982), (7, leaf 1983)]),
    (196, branch [(0, leaf 1756), (1, leaf 1984)]), (197, branch [(0, leaf 1774), (1, leaf 1985)]), (198,
    branch [(0, leaf 1776), (1, leaf 1984)]), (199, branch [(0, leaf 1777), (1, leaf 1986)]), (200, branch
    [(0, leaf 1756), (1, leaf 1987)]), (201, branch [(0, leaf 1761), (1, leaf 1988)]), (202, branch [(0,
    leaf 1765), (1, leaf 1987)]), (203, branch [(0, leaf 1781), (1, leaf 1989)]), (208, branch [(0, leaf
    1756), (1, leaf 1990)]), (209, branch [(0, leaf 1761), (1, leaf 1991)]), (210, branch [(0, leaf 1765),
    (1, leaf 1990)]), (211, branch [(0, leaf 1769), (1, leaf 1992)]), (224, branch [(0, leaf 1756), (1,
    leaf 1757), (3, leaf 1758), (7, leaf 1786)]), (225, branch [(0, leaf 1761), (1, leaf 1978), (3, leaf
    1979), (7, leaf 1980)]), (226, branch [(0, leaf 1765), (1, leaf 1766), (3, leaf 1767), (7, leaf
    1768)]), (227, branch [(0, leaf 1769), (1, leaf 1981), (3, leaf 1982), (7, leaf 1983)]), (228, branch
    [(0, leaf 1756), (1, leaf 1984)]), (229, branch [(0, leaf 1774), (1, leaf 1985)]), (230, branch [(0,
    leaf 1776), (1, leaf 1984)]), (231, branch [(0, leaf 1777), (1, leaf 1986)]), (232, branch [(0, leaf
    1756), (1, leaf 1987)]), (233, branch [(0, leaf 1761), (1, leaf 1988)]), (234, branch [(0, leaf 1765),
    (1, leaf 1987)]), (235, branch [(0, leaf 1781), (1, leaf 1989)]), (240, branch [(0, leaf 1756), (1,
    leaf 1990)]), (241, branch [(0, leaf 1761), (1, leaf 1991)]), (242, branch [(0, leaf 1765), (1, leaf
    1990)]), (243, branch [(0, leaf 1769), (1, leaf 1992)]), (255, leaf 1073)],
  branch [(0, leaf 1611), (1, leaf 1612), (3, leaf 1613), (7, leaf 1614), (15, leaf 1615), (31, leaf
    1616)],
  branch [(0, leaf 1617), (1, leaf 1618), (3, leaf 1619)],
  branch [(0, leaf 1620), (1, leaf 1621), (3, leaf 1622), (7, leaf 1623), (15, leaf 1624), (31, leaf
    1625)],
  branch [(0, leaf 1626), (1, leaf 1627), (3, leaf 1628), (7, leaf 1629), (15, leaf 1630), (31, leaf
    1631)],
  branch [(0, leaf 1632), (1, leaf 1633), (3, leaf 1634), (7, leaf 1635)],
  branch [(0, leaf 1636), (1, leaf 1637), (3, leaf 1638)],
  branch [(0, leaf 1639), (1, leaf 1640), (3, leaf 1641)],
  branch [(0, leaf 1642), (1, leaf 1643), (3, leaf 1644), (7, leaf 1645), (15, leaf 1646), (31, leaf
    1616)],
  branch [(0, leaf 1617), (1, leaf 1618), (3, leaf 1619)],
  branch [(0, leaf 1647), (1, leaf 1648), (3, leaf 1638)],
  branch [(0, leaf 1611), (1, leaf 1612), (3, leaf 1613), (7, leaf 1614), (15, leaf 1649), (31, leaf
    1616)],
  branch [(0, leaf 1650), (1, leaf 1651), (2, leaf 1652), (3, leaf 1619), (5, leaf 1653)],
  branch [(0, leaf 1620), (1, leaf 1621), (3, leaf 1622), (7, leaf 1623), (15, leaf 1654), (31, leaf
    1625)],
  branch [(0, leaf 1626), (1, leaf 1627), (3, leaf 1628), (7, leaf 1629), (15, leaf 1655), (31, leaf
    1631)],
  branch [(0, leaf 1632), (1, leaf 1633), (3, leaf 1634), (7, leaf 1635)],
  branch [(0, leaf 1636), (1, leaf 1637), (3, leaf 1638)],
  branch [(0, leaf 1656), (1, leaf 1657), (2, leaf 1658), (3, leaf 1659), (5, leaf 1660)],
  branch [(0, leaf 1661), (1, leaf 1662), (2, leaf 1663), (3, leaf 1641), (5, leaf 1664)],
  branch [(0, leaf 1665), (1, leaf 1666), (2, leaf 1667), (3, leaf 1668), (5, leaf 1669), (7, leaf 1670),
    (15, leaf 1671), (47, leaf 1672), (111, leaf 1673), (239, branch [(0, leaf 1993), (1, leaf 1994)]),
    (255, leaf 1616)],
  branch [(0, leaf 1650), (1, leaf 1651), (2, leaf 1652), (3, leaf 1619), (5, leaf 1653)],
  branch [(0, leaf 1674), (1, leaf 1675), (2, leaf 1638), (5, leaf 1676)],
  branch [(0, leaf 1677), (1, leaf 1678), (3, leaf 1679), (7, leaf 1680), (15, leaf 1681), (31, leaf
    1682), (63, leaf 1683), (127, leaf 1684), (128, branch [(0, leaf 1995), (1, leaf 1996), (3, leaf
    1997)]), (129, branch [(0, leaf 1998), (1, leaf 1999), (3, leaf 2000)]), (132, leaf 1685), (133, leaf
    1686), (136, leaf 1687), (137, leaf 1688), (144, leaf 1689), (145, leaf 1690), (160, branch [(0, leaf
    1995), (1, leaf 2001)]), (161, branch [(0, leaf 1998), (1, leaf 2002)]), (192, branch [(0, leaf 1995),
    (1, leaf 1996), (3, leaf 1997)]), (193, branch [(0, leaf 1998), (1, leaf 1999), (3, leaf 2000)]),
    (224, branch [(0, leaf 1995), (1, leaf 2001)]), (225, branch [(0, leaf 1998), (1, leaf 2002)]), (255,
    leaf 1691)],
  branch [(0, leaf 1692), (1, leaf 1693), (3, leaf 1694)],
  branch [(0, leaf 1695), (1, leaf 1696), (3, leaf 1697)],
  branch [(0, leaf 1698), (1, leaf 1699), (3, leaf 1700), (7, leaf 1701), (15, leaf 1702)],
  branch [(0, leaf 1703), (1, leaf 1704), (3, leaf 1705)],
  branch [(0, leaf 1706), (1, leaf 1693), (3, leaf 1694)],
  branch [(0, leaf 1692), (1, leaf 1707), (3, leaf 1694), (5, leaf 1708)],
  branch [(0, leaf 1709), (1, leaf 1696), (2, leaf 1710), (3, leaf 1697)],
  branch [(0, leaf 1698), (1, leaf 1699), (3, leaf 1700), (7, leaf 1701), (15, leaf 1702)],
  branch [(0, leaf 1711), (1, leaf 1712), (2, leaf 1521), (3, leaf 1713), (5, leaf 1523)],
  branch [(0, leaf 1714), (1, leaf 1715), (3, leaf 1705), (5, leaf 1716)],
  branch [(0, leaf 1717), (1, leaf 1707), (2, leaf 1718), (3, leaf 1694), (5, leaf 1708)],
  branch [(0, leaf 1719), (1, leaf 1720), (3, leaf 1721), (7, leaf 1722), (15, leaf 1723), (31, leaf
    1724), (63, leaf 1725), (127, leaf 1726), (128, branch [(0, leaf 2003), (1, leaf 2004), (3, leaf
    2005)]), (129, branch [(0, leaf 2003), (1, leaf 2006), (3, leaf 2007)]), (132, leaf 1727), (133, leaf
    1728), (136, leaf 1729), (137, leaf 1730), (144, leaf 1731), (145, leaf 1732), (160, branch [(0, leaf
    2003), (1, leaf 2008)]), (161, branch [(0, leaf 2003), (1, leaf 2009)]), (192, branch [(0, leaf 2003),
    (1, leaf 2004), (3, leaf 2005)]), (193, branch [(0, leaf 2003), (1, leaf 2006), (3, leaf 2007)]),
    (224, branch [(0, leaf 2003), (1, leaf 2008)]), (225, branch [(0, leaf 2003), (1, leaf 2009)]), (255,
    leaf 1733)],
  branch [(0, leaf 1734), (1, leaf 1735), (3, leaf 1736), (7, leaf 1737), (15, leaf 1738), (31, leaf
    1739), (63, leaf 1375), (127, leaf 1740), (255, branch [(0, leaf 2010), (1, leaf 2011)])],
  branch [(0, leaf 1415), (1, leaf 1416), (3, leaf 1741), (7, leaf 1742), (15, leaf 1743), (31, leaf
    1382)],
  branch [(0, leaf 1744), (1, leaf 1745), (3, leaf 1746), (7, leaf 1747), (15, leaf 1392)],
  branch [(0, leaf 1406), (1, leaf 1407), (3, leaf 1408), (7, leaf 1409), (15, leaf 1410)],
  branch [(0, leaf 1748), (1, leaf 1749), (3, leaf 1750), (7, leaf 1751), (15, leaf 1752), (31, leaf
    1358)],
  branch [(0, leaf 1415), (1, leaf 1416), (3, leaf 1417), (7, leaf 1742), (15, leaf 1363)],
  branch [(0, leaf 1753), (1, leaf 1754), (2, leaf 1755), (3, leaf 1756), (5, leaf 1757), (7, leaf 1758),
    (15, leaf 1759), (23, leaf 1760), (31, leaf 1761), (59, leaf 1762), (61, leaf 1763), (63, leaf 1426),
    (127, leaf 1764), (255, branch [(0, leaf 2012), (1, leaf 2011)])],
  branch [(0, leaf 1765), (1, leaf 1766), (2, leaf 1450), (3, leaf 1443), (5, leaf 1452), (7, leaf 1451),
    (15, leaf 1767), (31, leaf 1382)],
  branch [(0, leaf 1744), (1, leaf 1745), (3, leaf 1746), (7, leaf 1747), (15, leaf 1392)],
  branch [(0, leaf 1427), (1, leaf 1428), (2, leaf 1429), (3, leaf 1430), (5, leaf 1431), (7, leaf 1432),
    (15, leaf 1433)],
  branch [(0, leaf 1768), (1, leaf 1435), (2, leaf 1436), (3, leaf 1437), (5, leaf 1438), (7, leaf 1439),
    (15, leaf 1410)],
  branch [(0, leaf 1769), (1, leaf 1770), (2, leaf 1442), (3, leaf 1443), (5, leaf 1444), (7, leaf 1771),
    (15, leaf 1445), (47, leaf 1446), (111, leaf 1462), (239, branch [(0, leaf 1938), (1, leaf 2013)]),
    (255, leaf 1358)],
  branch [(0, leaf 1765), (1, leaf 1766), (2, leaf 1450), (3, leaf 1451), (5, leaf 1452), (11, leaf
    1363)],
  branch [(0, leaf 1772), (1, leaf 1461), (3, leaf 1462), (128, branch [(0, leaf 2014), (1, leaf 2015),
    (3, leaf 2016), (7, leaf 2017), (15, leaf 1944)]), (129, branch [(0, leaf 2018), (1, leaf 2019), (3,
    leaf 2020)]), (130, branch [(0, leaf 2021), (1, leaf 2022)]), (131, branch [(0, leaf 1950), (1, leaf
    2023)]), (132, branch [(0, leaf 2014), (1, leaf 2024)]), (133, branch [(0, leaf 1953), (1, leaf
    2025)]), (134, branch [(0, leaf 2026), (1, leaf 2022)]), (135, branch [(0, leaf 1956), (1, leaf
    2027)]), (136, leaf 1463), (137, leaf 1464), (139, leaf 1465), (143, leaf 1466), (144, leaf 1467),
    (145, leaf 1468), (147, leaf 1469), (151, leaf 1470), (159, leaf 1471), (160, branch [(0, leaf 2014),
    (1, leaf 1958)]), (161, branch [(0, leaf 2018), (1, leaf 1959)]), (162, branch [(0, leaf 2021), (1,
    leaf 2022)]), (163, branch [(0, leaf 1950), (1, leaf 2023)]), (164, branch [(0, leaf 2014), (1, leaf
    2024)]), (165, branch [(0, leaf 1953), (1, leaf 2025)]), (166, branch [(0, leaf 2026), (1, leaf
    2022)]), (167, branch [(0, leaf 1956), (1, leaf 2027)]), (191, leaf 1472), (192, branch [(0, leaf
    2014), (1, leaf 2015), (3, leaf 1960)]), (193, branch [(0, leaf 2018), (1, leaf 2019), (3, leaf
    2020)]), (194, branch [(0, leaf 2021), (1, leaf 2022)]), (195, branch [(0, leaf 1950), (1, leaf
    2023)]), (196, branch [(0, leaf 2014), (1, leaf 2024)]), (197, branch [(0, leaf 1953), (1, leaf
    2025)]), (198, branch [(0, leaf 2026), (1, leaf 2022)]), (199, branch [(0, leaf 1956), (1, leaf
    2027)]), (224, branch [(0, leaf 2014), (1, leaf 1958)]), (225, branch [(0, leaf 2018), (1, leaf
    1959)]), (226, branch [(0, leaf 2021), (1, leaf 2022)]), (227, branch [(0, leaf 1950), (1, leaf
    2023)]), (228, branch [(0, leaf 2014), (1, leaf 2024)]), (229, branch [(0, leaf 1953), (1, leaf
    2025)]), (230, branch [(0, leaf 2026), (1, leaf 2022)]), (231, branch [(0, leaf 1956), (1, leaf
    2027)]), (255, leaf 1473)],
  branch [(0, leaf 1773), (1, leaf 1774), (2, leaf 1775), (3, leaf 1776), (5, leaf 1777)],
  branch [(0, leaf 1778), (1, leaf 1643), (3, leaf 1779)],
  branch [(0, leaf 1780), (1, leaf 1781), (3, leaf 1782)],
  branch [(0, leaf 1773), (1, leaf 1774), (2, leaf 1775), (3, leaf 1776), (5, leaf 1777)],
  branch [(0, leaf 1783), (1, leaf 1784), (3, leaf 1785), (7, leaf 1786), (15, leaf 1787), (31, leaf
    1788), (64, leaf 1789), (65, leaf 1790), (95, leaf 1791), (192, branch [(0, leaf 2028), (1, leaf
    2029), (3, leaf 2030)]), (193, branch [(0, leaf 2031), (1, leaf 2032), (3, leaf 2033)]), (196, leaf
    1792), (197, leaf 1793), (200, leaf 1794), (201, leaf 1795), (208, leaf 1796), (209, leaf 1797), (223,
    leaf 1798), (224, branch [(0, leaf 2028), (1, leaf 2034)]), (225, branch [(0, leaf 2031), (1, leaf
    2035)])],
  branch [(0, leaf 1799), (1, leaf 1800), (3, leaf 1801), (64, leaf 1802), (65, leaf 1803), (192, leaf
    1804), (193, leaf 1805)],
  branch [(0, leaf 1806), (2, leaf 1807), (3, leaf 1808), (64, leaf 1809), (192, leaf 1810)],
  branch [(0, leaf 1811), (64, leaf 1812), (128, branch [(0, leaf 2036), (1, leaf 2037), (3, leaf 2038)]),
    (129, branch [(0, leaf 2036), (1, leaf 2039), (3, leaf 2040)]), (130, leaf 1813), (131, leaf 1814),
    (132, leaf 1815), (133, leaf 1816), (134, leaf 1817), (135, leaf 1818), (136, leaf 1819), (137, leaf
    1820), (143, leaf 1821), (144, leaf 1822), (145, leaf 1823), (159, leaf 1788), (160, branch [(0, leaf
    2036), (1, leaf 2034)]), (161, branch [(0, leaf 2036), (1, leaf 2035)]), (192, branch [(0, leaf 2041),
    (1, leaf 2042), (2, leaf 2043), (3, leaf 2038), (5, leaf 2044)]), (193, branch [(0, leaf 2045), (1,
    leaf 2046), (2, leaf 2047), (3, leaf 2040), (5, leaf 2048)]), (223, leaf 1798), (224, branch [(0, leaf
    2041), (1, leaf 2034), (2, leaf 2043)]), (225, branch [(0, leaf 2045), (1, leaf 2035), (2, leaf
    2047)])],
  branch [(0, leaf 1824), (1, leaf 1657), (2, leaf 1658), (3, leaf 1825), (5, leaf 1660), (7, leaf 1826),
    (15, leaf 1827), (31, leaf 1828)],
  branch [(0, leaf 1829), (1, leaf 1830), (3, leaf 1831)],
  branch [(0, leaf 1824), (1, leaf 1657), (2, leaf 1658), (3, leaf 1659), (5, leaf 1660)],
  branch [(0, leaf 1832), (1, leaf 1833), (5, leaf 1834), (64, leaf 1835), (65, leaf 1836), (69, leaf
    1837), (192, branch [(0, leaf 2049), (1, leaf 2050), (3, leaf 2051)]), (193, branch [(0, leaf 2052),
    (1, leaf 2053), (3, leaf 2054)]), (194, branch [(0, leaf 2055), (1, leaf 2056)]), (195, branch [(0,
    leaf 2057), (1, leaf 2058)]), (196, branch [(0, leaf 2049), (1, leaf 2059)]), (197, branch [(0, leaf
    2060), (1, leaf 2061)]), (198, branch [(0, leaf 2062), (1, leaf 2056)]), (199, branch [(0, leaf 2063),
    (1, leaf 2064)]), (200, branch [(0, leaf 2049), (1, leaf 2065)]), (201, branch [(0, leaf 2052), (1,
    leaf 2066)]), (202, branch [(0, leaf 2055), (1, leaf 2056)]), (203, branch [(0, leaf 2057), (1, leaf
    2058)]), (204, branch [(0, leaf 2049), (1, leaf 2059)]), (205, branch [(0, leaf 2060), (1, leaf
    2061)]), (206, branch [(0, leaf 2067), (1, leaf 2056)]), (207, branch [(0, leaf 2068), (1, leaf
    2069)]), (208, leaf 1838), (209, leaf 1839), (211, leaf 1840), (215, leaf 1841), (223, leaf 1842),
    (224, branch [(0, leaf 2049), (1, leaf 2070)]), (225, branch [(0, leaf 2052), (1, leaf 2071)]), (226,
    branch [(0, leaf 2055), (1, leaf 2056)]), (227, branch [(0, leaf 2057), (1, leaf 2058)]), (228, branch
    [(0, leaf 2049), (1, leaf 2059)]), (229, branch [(0, leaf 2060), (1, leaf 2061)]), (230, branch [(0,
    leaf 2062), (1, leaf 2056)]), (231, branch [(0, leaf 2063), (1, leaf 2064)]), (232, branch [(0, leaf
    2049), (1, leaf 2065)]), (233, branch [(0, leaf 2052), (1, leaf 2066)]), (234, branch [(0, leaf 2055),
    (1, leaf 2056)]), (235, branch [(0, leaf 2057), (1, leaf 2058)]), (236, branch [(0, leaf 2049), (1,
    leaf 2059)]), (237, branch [(0, leaf 2060), (1, leaf 2061)]), (238, branch [(0, leaf 2067), (1, leaf
    2056)]), (239, branch [(0, leaf 2072), (64, leaf 2073), (65, leaf 2074), (67, leaf 2075)]), (255, leaf
    1843)],
  branch [(0, leaf 1844), (1, leaf 1845), (3, leaf 1846), (7, leaf 1847), (64, leaf 1848), (65, leaf
    1849), (192, leaf 1850), (193, leaf 1851)],
  branch [(0, leaf 1852), (64, leaf 1853), (128, branch [(0, leaf 2076), (1, leaf 2077), (3, leaf 2078)]),
    (129, branch [(0, leaf 2076), (1, leaf 2079), (3, leaf 2080)]), (130, leaf 1854), (131, leaf 1855),
    (132, leaf 1856), (133, leaf 1857), (134, leaf 1858), (135, leaf 1859), (136, leaf 1860), (137, leaf
    1861), (143, leaf 1862), (144, leaf 1863), (145, leaf 1864), (160, branch [(0, leaf 2076), (1, leaf
    2081)]), (161, branch [(0, leaf 2076), (1, leaf 2082)]), (175, leaf 1683), (192, branch [(0, leaf
    2083), (1, leaf 2084), (2, leaf 2085), (3, leaf 2078), (5, leaf 2086)]), (193, branch [(0, leaf 2087),
    (1, leaf 2088), (2, leaf 2089), (3, leaf 2080), (5, leaf 2090)]), (224, branch [(0, leaf 2083), (1,
    leaf 2081), (2, leaf 2085)]), (225, branch [(0, leaf 2087), (1, leaf 2082), (2, leaf 2089)]), (239,
    leaf 1691)],
  branch [(0, leaf 1865), (1, leaf 1866), (3, leaf 1867), (64, leaf 1868), (65, leaf 1869), (192, leaf
    1870), (193, leaf 1871)],
  branch [(0, branch [(0, leaf 2091), (1, leaf 2092), (3, leaf 2093)]), (1, branch [(0, leaf 2091), (1,
    leaf 2092), (3, leaf 2094)]), (2, leaf 1872), (3, leaf 1873), (4, leaf 1874), (5, leaf 1875), (8, leaf
    1876), (9, leaf 1877), (16, leaf 1878), (17, leaf 1879), (32, branch [(0, leaf 2091), (1, leaf
    2095)]), (33, branch [(0, leaf 2091), (1, leaf 2095)]), (64, branch [(0, leaf 2096), (1, leaf 2097),
    (2, leaf 2098), (3, leaf 2099), (5, leaf 2100)]), (65, branch [(0, leaf 2101), (1, leaf 2102), (2,
    leaf 2103), (3, leaf 2104), (5, leaf 2105)]), (66, leaf 1880), (67, leaf 1881), (68, leaf 1882), (69,
    leaf 1883), (72, leaf 1884), (73, leaf 1885), (80, leaf 1886), (81, leaf 1887), (96, branch [(0, leaf
    2096), (1, leaf 2106), (2, leaf 2098)]), (97, branch [(0, leaf 2101), (1, leaf 2106), (2, leaf
    2103)]), (128, branch [(0, leaf 2107), (1, leaf 2108), (2, leaf 2109), (3, leaf 2093), (5, leaf
    2110)]), (129, branch [(0, leaf 2111), (1, leaf 2112), (2, leaf 2113), (3, leaf 2094), (5, leaf
    2114)]), (160, branch [(0, leaf 2107), (1, leaf 2095), (2, leaf 2109)]), (161, branch [(0, leaf 2111),
    (1, leaf 2095), (2, leaf 2113)]), (192, branch [(0, leaf 2115), (1, leaf 2116), (3, leaf 2117), (7,
    leaf 2118), (15, leaf 2119), (31, leaf 2120), (63, leaf 2121), (64, leaf 2122), (65, leaf 2123), (127,
    leaf 2124), (192, branch [(0, leaf 434), (1, leaf 435), (3, leaf 436)]), (193, branch [(0, leaf 437),
    (1, leaf 438), (3, leaf 439)]), (196, leaf 2125), (197, leaf 2126), (200, leaf 2127), (201, leaf
    2128), (208, leaf 2129), (209, leaf 2130), (224, branch [(0, leaf 434), (1, leaf 440)]), (225, branch
    [(0, leaf 437), (1, leaf 441)]), (255, leaf 2131), (448, leaf 2132), (449, leaf 2133), (511, leaf
    2134)]), (193, branch [(0, leaf 2135), (1, leaf 2136), (3, leaf 2137), (7, leaf 2138), (64, leaf
    2139), (65, leaf 2140), (192, branch [(0, leaf 442), (1, leaf 443), (3, leaf 444)]), (193, branch [(0,
    leaf 445), (1, leaf 446), (3, leaf 447)]), (196, leaf 2141), (197, leaf 2142), (200, leaf 2143), (201,
    leaf 2144), (208, leaf 2145), (209, leaf 2146), (224, leaf 2147), (225, leaf 2148), (448, leaf 2149),
    (449, leaf 2150)]), (194, leaf 1888), (195, leaf 1889), (196, leaf 1890), (197, leaf 1891), (200, leaf
    1892), (201, leaf 1893), (208, leaf 1894), (209, leaf 1895), (224, branch [(0, leaf 2115), (1, leaf
    2151), (3, leaf 2152), (64, leaf 2122), (192, branch [(0, leaf 434), (1, leaf 448)]), (194, leaf
    2153), (196, leaf 2125), (200, leaf 2127), (208, leaf 2129), (224, branch [(0, leaf 434), (1, leaf
    448)]), (448, leaf 2132)]), (225, branch [(0, leaf 2135), (1, leaf 2154), (3, leaf 2155), (64, leaf
    2139), (192, branch [(0, leaf 442), (1, leaf 448)]), (194, leaf 2156), (196, leaf 2141), (200, leaf
    2143), (208, leaf 2145), (224, leaf 2147), (448, leaf 2149)])],
  branch [(0, leaf 1896), (1, leaf 1897), (3, leaf 1898), (7, leaf 1899), (15, leaf 1900), (31, leaf
    1901), (63, leaf 1902), (127, leaf 1903), (255, branch [(0, leaf 2157), (1, leaf 2158)])],
  branch [(0, leaf 1904), (1, leaf 1905), (3, leaf 1906), (7, leaf 1907), (15, leaf 1908)],
  branch [(0, leaf 1909), (1, leaf 1910), (3, leaf 1911), (7, leaf 1912), (15, leaf 1913), (31, leaf
    1914), (63, leaf 1915), (127, leaf 1916), (255, branch [(0, leaf 2159), (1, leaf 2160), (3, leaf
    2161), (7, leaf 2162)])],
  branch [(0, leaf 1917), (1, leaf 1918), (3, leaf 1919), (7, leaf 1920), (15, leaf 1921), (31, leaf
    1922)],
  branch [(0, leaf 1923), (1, leaf 1924), (3, leaf 1925), (7, leaf 1926), (15, leaf 1927)],
  branch [(0, leaf 1896), (1, leaf 1897), (3, leaf 1898), (7, leaf 1928), (15, leaf 1929), (31, leaf
    1930), (63, leaf 1931), (127, leaf 1903), (255, branch [(0, leaf 2157), (1, leaf 2158)])],
  branch [(0, leaf 1932), (1, leaf 1933), (3, leaf 1934), (7, leaf 1935), (15, leaf 1936), (31, leaf
    1937)],
  branch [(0, leaf 1909), (1, leaf 1910), (3, leaf 1911), (7, leaf 1912), (15, leaf 1913), (31, leaf
    1914), (63, leaf 1915), (127, leaf 1916), (255, branch [(0, leaf 2159), (1, leaf 2160), (3, leaf
    2161), (7, leaf 2162)])],
  branch [(0, leaf 1938), (1, leaf 1939), (3, leaf 1940), (7, leaf 1941), (15, leaf 1942)],
  branch [(0, leaf 1943), (1, leaf 1944), (3, leaf 1945), (7, leaf 1946), (15, leaf 1947), (31, leaf
    1922)],
  branch [(0, leaf 1948), (1, leaf 1949), (3, leaf 1950), (7, leaf 1951), (15, leaf 1927)],
  branch [(0, leaf 1896), (1, leaf 1897), (3, leaf 1898), (7, leaf 1952), (15, leaf 1953), (31, leaf
    1954), (63, leaf 1955), (127, leaf 1903), (255, branch [(0, leaf 2157), (1, leaf 2158)])],
  branch [(0, leaf 1956), (1, leaf 1957), (2, leaf 1958), (3, leaf 1959), (5, leaf 1960), (6, leaf 1961),
    (7, leaf 1962), (11, leaf 1963), (15, leaf 1964)],
  branch [(0, leaf 1965), (1, leaf 1966), (2, leaf 1967), (3, leaf 1968), (5, leaf 1969), (6, leaf 1970),
    (7, leaf 1971), (11, leaf 1972), (15, leaf 1973), (47, leaf 1974), (111, leaf 1975), (239, branch [(0,
    leaf 2163), (1, leaf 2164)]), (255, leaf 1922)],
  branch [(0, leaf 1976), (1, leaf 1977), (3, leaf 1978), (7, leaf 1979), (128, branch [(0, leaf 2165),
    (1, leaf 2166), (3, leaf 2167), (7, leaf 2168), (15, leaf 2169)]), (129, branch [(0, leaf 2170), (1,
    leaf 2171), (3, leaf 2172), (7, leaf 2173)]), (130, branch [(0, leaf 2174), (1, leaf 2175), (3, leaf
    2176), (7, leaf 2177)]), (131, branch [(0, leaf 2178), (1, leaf 2179), (3, leaf 2180), (7, leaf
    2181)]), (132, branch [(0, leaf 2165), (1, leaf 2182)]), (133, branch [(0, leaf 2183), (1, leaf
    2184)]), (134, branch [(0, leaf 2185), (1, leaf 2182)]), (135, branch [(0, leaf 2186), (1, leaf
    2187)]), (136, branch [(0, leaf 2165), (1, leaf 2188)]), (137, branch [(0, leaf 2170), (1, leaf
    2189)]), (138, branch [(0, leaf 2174), (1, leaf 2188)]), (139, branch [(0, leaf 2190), (1, leaf
    2191)]), (140, leaf 1980), (141, leaf 1981), (143, leaf 1982), (144, branch [(0, leaf 2165), (1, leaf
    2192)]), (145, branch [(0, leaf 2170), (1, leaf 2193)]), (146, branch [(0, leaf 2174), (1, leaf
    2192)]), (147, branch [(0, leaf 2178), (1, leaf 2194)]), (148, leaf 1983), (149, leaf 1984), (151,
    leaf 1985), (152, leaf 1986), (153, leaf 1987), (155, leaf 1988), (159, leaf 1989), (160, branch [(0,
    leaf 2165), (1, leaf 2166), (3, leaf 2167), (7, leaf 2195)]), (161, branch [(0, leaf 2170), (1, leaf
    2171), (3, leaf 2172), (7, leaf 2173)]), (162, branch [(0, leaf 2174), (1, leaf 2175), (3, leaf 2176),
    (7, leaf 2177)]), (163, branch [(0, leaf 2178), (1, leaf 2179), (3, leaf 2180), (7, leaf 2181)]),
    (164, branch [(0, leaf 2165), (1, leaf 2182)]), (165, branch [(0, leaf 2183), (1, leaf 2184)]), (166,
    branch [(0, leaf 2185), (1, leaf 2182)]), (167, branch [(0, leaf 2186), (1, leaf 2187)]), (168, branch
    [(0, leaf 2165), (1, leaf 2188)]), (169, branch [(0, leaf 2170), (1, leaf 2189)]), (170, branch [(0,
    leaf 2174), (1, leaf 2188)]), (171, branch [(0, leaf 2190), (1, leaf 2191)]), (176, branch [(0, leaf
    2165), (1, leaf 2192)]), (177, branch [(0, leaf 2170), (1, leaf 2193)]), (178, branch [(0, leaf 2174),
    (1, leaf 2192)]), (179, branch [(0, leaf 2178), (1, leaf 2194)]), (192, branch [(0, leaf 2165), (1,
    leaf 2166), (3, leaf 2167), (7, leaf 2196)]), (193, branch [(0, leaf 2170), (1, leaf 2171), (3, leaf
    2172), (7, leaf 2173)]), (194, branch [(0, leaf 2174), (1, leaf 2175), (3, leaf 2176), (7, leaf
    2177)]), (195, branch [(0, leaf 2178), (1, leaf 2179), (3, leaf 2180), (7, leaf 2181)]), (196, branch
    [(0, leaf 2165), (1, leaf 2182)]), (197, branch [(0, leaf 2183), (1, leaf 2184)]), (198, branch [(0,
    leaf 2185), (1, leaf 2182)]), (199, branch [(0, leaf 2186), (1, leaf 2187)]), (200, branch [(0, leaf
    2165), (1, leaf 2188)]), (201, branch [(0, leaf 2170), (1, leaf 2189)]), (202, branch [(0, leaf 2174),
    (1, leaf 2188)]), (203, branch [(0, leaf 2190), (1, leaf 2191)]), (208, branch [(0, leaf 2165), (1,
    leaf 2192)]), (209, branch [(0, leaf 2170), (1, leaf 2193)]), (210, branch [(0, leaf 2174), (1, leaf
    2192)]), (211, branch [(0, leaf 2178), (1, leaf 2194)]), (224, branch [(0, leaf 2165), (1, leaf 2166),
    (3, leaf 2167), (7, leaf 2195)]), (225, branch [(0, leaf 2170), (1, leaf 2171), (3, leaf 2172), (7,
    leaf 2173)]), (226, branch [(0, leaf 2174), (1, leaf 2175), (3, leaf 2176), (7, leaf 2177)]), (227,
    branch [(0, leaf 2178), (1, leaf 2179), (3, leaf 2180), (7, leaf 2181)]), (228, branch [(0, leaf
    2165), (1, leaf 2182)]), (229, branch [(0, leaf 2183), (1, leaf 2184)]), (230, branch [(0, leaf 2185),
    (1, leaf 2182)]), (231, branch [(0, leaf 2186), (1, leaf 2187)]), (232, branch [(0, leaf 2165), (1,
    leaf 2188)]), (233, branch [(0, leaf 2170), (1, leaf 2189)]), (234, branch [(0, leaf 2174), (1, leaf
    2188)]), (235, branch [(0, leaf 2190), (1, leaf 2191)]), (240, branch [(0, leaf 2165), (1, leaf
    2192)]), (241, branch [(0, leaf 2170), (1, leaf 2193)]), (242, branch [(0, leaf 2174), (1, leaf
    2192)]), (243, branch [(0, leaf 2178), (1, leaf 2194)])],
  branch [(0, leaf 1990), (1, leaf 1991), (3, leaf 1992), (7, leaf 1993), (15, leaf 1994), (31, leaf
    1995), (63, leaf 1996), (127, leaf 1997), (255, branch [(0, leaf 2197), (1, leaf 2198)])],
  branch [(0, leaf 1998), (1, leaf 1999), (3, leaf 2000), (7, leaf 2001), (15, leaf 2002), (31, leaf
    2003), (63, leaf 2004), (127, leaf 2005), (255, branch [(0, leaf 2199), (1, leaf 2200)])],
  branch [(0, leaf 2006), (1, leaf 2007), (3, leaf 2008), (7, leaf 2009), (15, leaf 2010), (31, leaf
    2011)],
  branch [(0, leaf 2012), (1, leaf 2013), (3, leaf 2014), (7, leaf 2015), (15, leaf 2016)],
  branch [(0, leaf 2017), (1, leaf 2018), (3, leaf 2019), (7, leaf 2020), (15, leaf 2021), (31, leaf
    2022), (63, leaf 2023), (127, leaf 2024), (255, branch [(0, leaf 2201), (1, leaf 2202)])],
  branch [(0, leaf 1990), (1, leaf 1991), (3, leaf 1992), (7, leaf 1993), (15, leaf 1994), (31, leaf
    1995), (63, leaf 1996), (127, leaf 1997), (255, branch [(0, leaf 2197), (1, leaf 2198)])],
  branch [(0, leaf 1997), (128, leaf 2025), (129, leaf 2026), (131, leaf 2027), (135, leaf 2028), (143,
    leaf 2029), (159, leaf 2011)],
  branch [(0, leaf 2030), (1, leaf 2031), (3, leaf 2032), (7, leaf 2033), (15, leaf 2034), (31, leaf
    2035), (63, leaf 2036), (127, leaf 2037), (255, branch [(0, leaf 2203), (1, leaf 2204)])],
  branch [(0, leaf 2012), (1, leaf 2013), (3, leaf 2014), (7, leaf 2015), (15, leaf 2038), (31, leaf
    2039), (63, leaf 2040), (127, leaf 1997), (255, branch [(0, leaf 2205), (1, leaf 2198)])],
  branch [(0, leaf 1997), (128, leaf 2025), (129, leaf 2026), (131, leaf 2027), (135, leaf 2028), (143,
    leaf 2029), (159, leaf 2011)],
  branch [(0, leaf 2041), (1, leaf 2042), (3, leaf 2043), (7, leaf 2044), (15, leaf 2045), (31, leaf
    2046)],
  branch [(0, leaf 2047), (1, leaf 2048), (3, leaf 2049), (7, leaf 2050), (15, leaf 2051)],
  branch [(0, leaf 2052), (1, leaf 2053), (3, leaf 2054), (7, leaf 2055), (15, leaf 2016)],
  branch [(0, leaf 1998), (1, leaf 1999), (3, leaf 2000), (7, leaf 2056), (15, leaf 2057), (31, leaf
    2058), (63, leaf 2059), (127, leaf 2005), (255, branch [(0, leaf 2199), (1, leaf 2200)])],
  branch [(0, leaf 2060), (1, leaf 2061), (3, leaf 2062), (7, leaf 2063), (15, leaf 2064), (31, leaf
    2065)],
  branch [(0, leaf 2066), (1, leaf 2067), (3, leaf 2068), (7, leaf 2069), (15, leaf 2070), (31, leaf
    2071)],
  branch [(0, leaf 2006), (1, leaf 2007), (3, leaf 2008), (7, leaf 2009), (15, leaf 2010), (31, leaf
    2011)],
  branch [(0, leaf 2030), (1, leaf 2031), (3, leaf 2032), (7, leaf 2033), (15, leaf 2072)],
  branch [(0, leaf 2012), (1, leaf 2013), (3, leaf 2014), (7, leaf 2015), (15, leaf 2016)],
  branch [(0, leaf 2025), (1, leaf 2026), (3, leaf 2027), (7, leaf 2028), (15, leaf 2016)],
  branch [(0, leaf 2073), (1, leaf 2074), (3, leaf 2075), (7, leaf 2076), (15, leaf 2077), (31, leaf
    2078), (63, leaf 2079), (127, leaf 2080), (255, branch [(0, leaf 2206), (1, leaf 2207)])],
  branch [(0, leaf 1990), (1, leaf 1991), (3, leaf 1992), (7, leaf 1993), (15, leaf 1994), (31, leaf
    1995), (63, leaf 1996), (127, leaf 1997), (255, branch [(0, leaf 2197), (1, leaf 2198)])],
  branch [(0, leaf 2030), (1, leaf 2031), (3, leaf 2032), (7, leaf 2033), (15, leaf 2034), (31, leaf
    2071)],
  branch [(0, leaf 2012), (1, leaf 2013), (3, leaf 2014), (7, leaf 2015), (15, leaf 2038), (31, leaf
    2011)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0256
