/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0768.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0768

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1771), (1, leaf 1772)],
  branch [(0, leaf 1781), (1, leaf 1782)],
  branch [(0, leaf 1773), (1, leaf 1774)],
  branch [(0, leaf 1777), (1, leaf 1778)],
  branch [(0, leaf 1771), (1, leaf 1772)],
  branch [(0, leaf 1775), (1, leaf 1776)],
  branch [(0, leaf 1777), (1, leaf 1778)],
  branch [(0, leaf 1771), (1, leaf 1772)],
  branch [(0, leaf 1783), (1, leaf 1784)],
  branch [(0, leaf 1773), (1, leaf 1774)],
  branch [(0, leaf 1771), (1, leaf 1772)],
  branch [(0, leaf 1785), (128, branch [(0, leaf 1116), (1, leaf 1117)]), (129, leaf 1786), (130, leaf 1787), (131, leaf 1788), (132, leaf 1789), (136, leaf 1790), (144, leaf 1791), (160, branch [(0, leaf 1116), (1, leaf 1117)]), (192,
    branch [(0, leaf 1116), (1, leaf 1117)]), (224, branch [(0, leaf 1116), (1, leaf 1117)])],
  branch [(0, leaf 1792), (1, leaf 1793), (3, leaf 1794), (7, leaf 1795), (15, leaf 1796), (31, leaf 1797)],
  branch [(0, leaf 1798), (1, leaf 1799)],
  branch [(0, leaf 1800), (1, leaf 1801), (3, leaf 1802), (7, leaf 1803), (15, leaf 1804), (31, leaf 1805)],
  branch [(0, leaf 1806), (1, leaf 1807), (3, leaf 1808), (7, leaf 1809), (15, leaf 1810), (31, leaf 1811)],
  branch [(0, leaf 1812), (1, leaf 1813)],
  branch [(0, leaf 1814), (1, leaf 1815), (3, leaf 1816), (7, leaf 1817), (15, leaf 1818), (31, leaf 1797)],
  branch [(0, leaf 1798), (1, leaf 1799)],
  branch [(0, leaf 1819), (1, leaf 1820)],
  branch [(0, leaf 1792), (1, leaf 1793), (3, leaf 1794), (7, leaf 1795), (15, leaf 1796), (31, leaf 1797)],
  branch [(0, leaf 1798), (1, leaf 1799)],
  branch [(0, leaf 1821), (1, leaf 1822)],
  branch [(0, leaf 1812), (1, leaf 1813)],
  branch [(0, leaf 1823), (1, leaf 1824), (2, leaf 1825), (3, leaf 1826), (7, leaf 1827), (15, leaf 1828), (31, leaf 1797)],
  branch [(0, leaf 1798), (1, leaf 1799)],
  branch [(0, leaf 1819), (1, leaf 1820)],
  branch [(0, leaf 1829), (128, branch [(0, leaf 1118), (1, leaf 1119)]), (129, leaf 1830), (130, leaf 1831), (131, leaf 1767), (132, leaf 1832), (136, leaf 1833), (144, leaf 1834), (160, branch [(0, leaf 1118), (1, leaf 1119)]), (192,
    branch [(0, leaf 1118), (1, leaf 1119)]), (224, branch [(0, leaf 1118), (1, leaf 1119)])],
  branch [(0, leaf 1835), (1, leaf 1836)],
  branch [(0, leaf 1837), (1, leaf 1838)],
  branch [(0, leaf 1839), (1, leaf 1840)],
  branch [(0, leaf 1841), (1, leaf 1842)],
  branch [(0, leaf 1837), (1, leaf 1838)],
  branch [(0, leaf 1839), (1, leaf 1840)],
  branch [(0, leaf 1839), (1, leaf 1843)],
  branch [(0, leaf 1844), (1, leaf 1845)],
  branch [(0, leaf 1846), (1, leaf 1847)],
  branch [(0, leaf 1835), (1, leaf 1836)],
  branch [(0, leaf 1837), (1, leaf 1838)],
  branch [(0, leaf 1839), (1, leaf 1840)],
  branch [(0, leaf 1835), (1, leaf 1836)],
  branch [(0, leaf 1837), (1, leaf 1838)],
  branch [(0, leaf 1839), (1, leaf 1840)],
  branch [(0, leaf 1841), (1, leaf 1842)],
  branch [(0, leaf 1783), (1, leaf 1848)],
  branch [(0, leaf 1846), (1, leaf 1847)],
  branch [(0, leaf 1835), (1, leaf 1836)],
  branch [(0, leaf 1837), (1, leaf 1838)],
  branch [(0, leaf 1839), (1, leaf 1840)],
  branch [(0, leaf 1849), (128, branch [(0, leaf 1120), (1, leaf 1121)]), (129, leaf 1850), (130, leaf 1851), (131, leaf 1788), (132, leaf 1852), (136, leaf 1853), (144, leaf 1854), (160, branch [(0, leaf 1120), (1, leaf 1121)]), (192,
    branch [(0, leaf 1120), (1, leaf 1121)]), (224, branch [(0, leaf 1120), (1, leaf 1121)])],
  branch [(0, leaf 1670), (1, leaf 1671)],
  branch [(0, leaf 1672), (1, leaf 1673), (3, leaf 1674), (7, leaf 1855), (15, leaf 1856), (31, leaf 1653)],
  branch [(0, leaf 1642), (1, leaf 1643), (3, leaf 1644), (7, leaf 1857), (39, leaf 1858), (103, leaf 1859), (231, branch [(0, leaf 1122), (1, leaf 1123), (3, leaf 1124), (7, leaf 1125), (39, leaf 1126), (103, leaf 1127), (231, leaf 1128),
    (487, branch [(0, leaf 291), (1, leaf 292)]), (495, leaf 1129), (503, leaf 1130)]), (239, branch [(0, leaf 1122), (1, leaf 1131)]), (247, branch [(0, leaf 1122), (1, leaf 1132)]), (255, leaf 1647)],
  branch [(0, leaf 1684), (1, leaf 1685)],
  branch [(0, leaf 1686), (1, leaf 1687), (2, leaf 1688), (3, leaf 1689), (7, leaf 1860), (39, leaf 1861), (103, leaf 1862), (231, branch [(0, leaf 1133), (1, leaf 1134)]), (239, branch [(0, leaf 1133), (1, leaf 1134)]), (247, leaf 1653)],
  branch [(0, leaf 1654), (1, leaf 1655)],
  branch [(0, leaf 1692), (128, branch [(0, leaf 1112), (1, leaf 1113)]), (129, leaf 1693), (130, leaf 1694), (131, leaf 1695), (132, leaf 1696), (135, leaf 1697), (136, leaf 1698), (143, leaf 1699), (144, leaf 1700), (160, branch [(0, leaf
    1112), (1, leaf 1113)]), (192, branch [(0, leaf 1112), (1, leaf 1113)]), (224, branch [(0, leaf 1112), (1, leaf 1113)])],
  branch [(0, leaf 1748), (1, leaf 1749)],
  branch [(0, leaf 1750), (1, leaf 1751), (3, leaf 1752), (7, leaf 1753), (15, leaf 1754), (31, leaf 1706)],
  branch [(0, leaf 1707), (1, leaf 1708)],
  branch [(0, leaf 1755), (1, leaf 1730)],
  branch [(0, leaf 1709), (1, leaf 1710)],
  branch [(0, leaf 1863), (1, leaf 1864), (2, leaf 1865), (3, leaf 1713), (7, leaf 1714), (15, leaf 1866), (31, leaf 1716)],
  branch [(0, leaf 1867), (1, leaf 1868), (2, leaf 1869), (3, leaf 1870), (7, leaf 1871), (15, leaf 1872), (31, leaf 1728)],
  branch [(0, leaf 1729), (1, leaf 1730)],
  branch [(0, leaf 1756), (1, leaf 1757)],
  branch [(0, leaf 1758), (1, leaf 1759), (2, leaf 1760), (3, leaf 1761), (7, leaf 1762), (15, leaf 1763), (31, leaf 1706)],
  branch [(0, leaf 1707), (1, leaf 1708)],
  branch [(0, leaf 1709), (1, leaf 1710)],
  branch [(0, leaf 1764), (128, branch [(0, leaf 1114), (1, leaf 1115)]), (129, leaf 1765), (130, leaf 1766), (131, leaf 1767), (132, leaf 1768), (136, leaf 1769), (144, leaf 1770), (160, branch [(0, leaf 1114), (1, leaf 1115)]), (192,
    branch [(0, leaf 1114), (1, leaf 1115)]), (224, branch [(0, leaf 1114), (1, leaf 1115)])],
  branch [(0, leaf 1781), (1, leaf 1782)],
  branch [(0, leaf 1773), (1, leaf 1774)],
  branch [(0, leaf 1777), (1, leaf 1778)],
  branch [(0, leaf 1873), (1, leaf 1772)],
  branch [(0, leaf 1775), (1, leaf 1776)],
  branch [(0, leaf 1777), (1, leaf 1778)],
  branch [(0, leaf 1873), (1, leaf 1772)],
  branch [(0, leaf 1783), (1, leaf 1784)],
  branch [(0, leaf 1773), (1, leaf 1774)],
  branch [(0, leaf 1873), (1, leaf 1772)],
  branch [(0, leaf 1785), (128, branch [(0, leaf 1116), (1, leaf 1117)]), (129, leaf 1786), (130, leaf 1787), (131, leaf 1788), (132, leaf 1789), (136, leaf 1790), (144, leaf 1791), (160, branch [(0, leaf 1116), (1, leaf 1117)]), (192,
    branch [(0, leaf 1116), (1, leaf 1117)]), (224, branch [(0, leaf 1116), (1, leaf 1117)])],
  branch [(0, leaf 1874), (1, leaf 1875)],
  branch [(0, leaf 1783), (1, leaf 1875)],
  branch [(0, leaf 1874), (1, leaf 1875)],
  branch [(0, leaf 1876), (128, branch [(0, leaf 1135), (1, leaf 1136)]), (129, leaf 1875), (130, leaf 1877), (132, leaf 1852), (136, leaf 1878), (144, leaf 1879), (160, branch [(0, leaf 1135), (1, leaf 1136)]), (192, branch [(0, leaf
    1135), (1, leaf 1136)]), (224, branch [(0, leaf 1135), (1, leaf 1136)])],
  branch [(0, leaf 1812), (1, leaf 1813)],
  branch [(0, leaf 1821), (1, leaf 1822)],
  branch [(0, leaf 1812), (1, leaf 1813)],
  branch [(0, leaf 1880), (1, leaf 1824), (3, leaf 1826), (7, leaf 1881), (39, leaf 1882), (64, leaf 1883), (103, leaf 1884), (231, branch [(0, leaf 1137), (1, leaf 1138)]), (239, branch [(0, leaf 1137), (1, leaf 1138)]), (247, leaf 1797)],
  branch [(0, leaf 1798), (1, leaf 1799)],
  branch [(0, leaf 1829), (128, branch [(0, leaf 1118), (1, leaf 1119)]), (129, leaf 1830), (130, leaf 1831), (131, leaf 1885), (132, leaf 1832), (136, leaf 1833), (144, leaf 1834), (160, branch [(0, leaf 1118), (1, leaf 1119)]), (192,
    branch [(0, leaf 1118), (1, leaf 1119)]), (224, branch [(0, leaf 1118), (1, leaf 1119)])],
  branch [(0, leaf 1846), (1, leaf 1847)],
  branch [(0, leaf 1783), (1, leaf 1848)],
  branch [(0, leaf 1846), (1, leaf 1847)],
  branch [(0, leaf 1835), (1, leaf 1836)],
  branch [(0, leaf 1886), (1, leaf 1887)],
  branch [(0, leaf 1839), (1, leaf 1840)],
  branch [(0, leaf 1849), (128, branch [(0, leaf 1120), (1, leaf 1121)]), (129, leaf 1850), (130, leaf 1851), (131, leaf 1788), (132, leaf 1852), (136, leaf 1853), (144, leaf 1854), (160, branch [(0, leaf 1120), (1, leaf 1121)]), (192,
    branch [(0, leaf 1120), (1, leaf 1121)]), (224, branch [(0, leaf 1120), (1, leaf 1121)])],
  branch [(0, leaf 1783), (1, leaf 1875)],
  branch [(0, leaf 1888), (64, branch [(0, leaf 1139), (1, leaf 1136)]), (65, leaf 1875), (66, leaf 1877), (68, leaf 1852), (72, leaf 1878), (80, leaf 1879), (96, branch [(0, leaf 1139), (1, leaf 1136)]), (128, branch [(0, leaf 1140), (1,
    leaf 1136)]), (160, branch [(0, leaf 1140), (1, leaf 1136)]), (192, branch [(0, leaf 1141), (64, leaf 1142), (192, branch [(0, leaf 293), (1, leaf 294)]), (193, leaf 1136), (194, leaf 1143), (196, leaf 1144), (200, leaf 1145), (208,
    leaf 1146), (224, branch [(0, leaf 293), (1, leaf 294)]), (448, leaf 1147)]), (224, branch [(0, leaf 1141), (64, leaf 1142), (192, branch [(0, leaf 293), (1, leaf 294)]), (193, leaf 1136), (194, leaf 1143), (196, leaf 1144), (200, leaf
    1145), (208, leaf 1146), (224, branch [(0, leaf 293), (1, leaf 294)]), (448, leaf 1147)])],
  branch [(0, leaf 1889), (1, leaf 1890), (3, leaf 1891), (7, leaf 1892), (15, leaf 1893), (31, leaf 1894)],
  branch [(0, leaf 1895), (1, leaf 1896)],
  branch [(0, leaf 1897), (1, leaf 1898)],
  branch [(0, leaf 1899), (1, leaf 1900), (3, leaf 1901), (7, leaf 1902), (15, leaf 1903), (31, leaf 1894)],
  branch [(0, leaf 1904), (1, leaf 1905), (3, leaf 1906), (7, leaf 1907), (15, leaf 1908), (31, leaf 1909)],
  branch [(0, leaf 1910), (1, leaf 1911)],
  branch [(0, leaf 1912), (1, leaf 1913)],
  branch [(0, leaf 1914), (1, leaf 1915), (2, leaf 1916), (3, leaf 1917), (7, leaf 1918), (15, leaf 1919), (31, leaf 1894)],
  branch [(0, leaf 1895), (1, leaf 1896)],
  branch [(0, leaf 1920), (128, branch [(0, leaf 1148), (1, leaf 1149)]), (129, leaf 1921), (130, leaf 1922), (131, leaf 1923), (132, leaf 1924), (136, leaf 1925), (144, leaf 1926), (160, branch [(0, leaf 1148), (1, leaf 1149)]), (192,
    branch [(0, leaf 1148), (1, leaf 1149)]), (224, branch [(0, leaf 1148), (1, leaf 1149)])],
  branch [(0, leaf 1927), (1, leaf 1928)],
  branch [(0, leaf 1929), (1, leaf 1930)],
  branch [(0, leaf 1931), (1, leaf 1932)],
  branch [(0, leaf 1933), (1, leaf 1934)],
  branch [(0, leaf 1927), (1, leaf 1928)],
  branch [(0, leaf 1933), (1, leaf 1934)],
  branch [(0, leaf 1927), (1, leaf 1928)],
  branch [(0, leaf 1935), (1, leaf 1936)],
  branch [(0, leaf 1937), (1, leaf 1930)],
  branch [(0, leaf 1931), (1, leaf 1932)],
  branch [(0, leaf 1927), (1, leaf 1928)],
  branch [(0, leaf 1938), (128, branch [(0, leaf 1150), (1, leaf 1151)]), (129, leaf 1930), (130, leaf 1939), (132, leaf 1940), (136, leaf 1941), (144, leaf 1942), (160, branch [(0, leaf 1150), (1, leaf 1151)]), (192, branch [(0, leaf
    1150), (1, leaf 1151)]), (224, branch [(0, leaf 1150), (1, leaf 1151)])],
  branch [(0, leaf 1943), (1, leaf 1944)],
  branch [(0, leaf 1945), (1, leaf 1946)],
  branch [(0, leaf 1947), (1, leaf 1948)],
  branch [(0, leaf 1949), (1, leaf 1944)],
  branch [(0, leaf 1943), (1, leaf 1944)],
  branch [(0, leaf 1950), (128, branch [(0, leaf 1152), (1, leaf 1153)]), (129, leaf 1944), (130, leaf 1951), (132, leaf 1952), (136, leaf 1941), (144, leaf 1953), (160, branch [(0, leaf 1152), (1, leaf 1153)]), (192, branch [(0, leaf
    1152), (1, leaf 1153)]), (224, branch [(0, leaf 1152), (1, leaf 1153)])]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 768) (leaf 0))

private theorem checked768_772 (i : Nat) (hl : 768 ≤ i) (hh : i < 772) :
    checkRoot i = true :=
  checkBlock_sound (start := 768) (count := 4) rfl i hl hh
private theorem checked772_776 (i : Nat) (hl : 772 ≤ i) (hh : i < 776) :
    checkRoot i = true :=
  checkBlock_sound (start := 772) (count := 4) rfl i hl hh
private theorem checked768_776 (i : Nat) (hl : 768 ≤ i) (hh : i < 776) :
    checkRoot i = true :=
  replay_split checked768_772 checked772_776 i hl hh
private theorem checked776_780 (i : Nat) (hl : 776 ≤ i) (hh : i < 780) :
    checkRoot i = true :=
  checkBlock_sound (start := 776) (count := 4) rfl i hl hh
private theorem checked780_784 (i : Nat) (hl : 780 ≤ i) (hh : i < 784) :
    checkRoot i = true :=
  checkBlock_sound (start := 780) (count := 4) rfl i hl hh
private theorem checked776_784 (i : Nat) (hl : 776 ≤ i) (hh : i < 784) :
    checkRoot i = true :=
  replay_split checked776_780 checked780_784 i hl hh
private theorem checked768_784 (i : Nat) (hl : 768 ≤ i) (hh : i < 784) :
    checkRoot i = true :=
  replay_split checked768_776 checked776_784 i hl hh
private theorem checked784_788 (i : Nat) (hl : 784 ≤ i) (hh : i < 788) :
    checkRoot i = true :=
  checkBlock_sound (start := 784) (count := 4) rfl i hl hh
private theorem checked788_792 (i : Nat) (hl : 788 ≤ i) (hh : i < 792) :
    checkRoot i = true :=
  checkBlock_sound (start := 788) (count := 4) rfl i hl hh
private theorem checked784_792 (i : Nat) (hl : 784 ≤ i) (hh : i < 792) :
    checkRoot i = true :=
  replay_split checked784_788 checked788_792 i hl hh
private theorem checked792_796 (i : Nat) (hl : 792 ≤ i) (hh : i < 796) :
    checkRoot i = true :=
  checkBlock_sound (start := 792) (count := 4) rfl i hl hh
private theorem checked796_800 (i : Nat) (hl : 796 ≤ i) (hh : i < 800) :
    checkRoot i = true :=
  checkBlock_sound (start := 796) (count := 4) rfl i hl hh
private theorem checked792_800 (i : Nat) (hl : 792 ≤ i) (hh : i < 800) :
    checkRoot i = true :=
  replay_split checked792_796 checked796_800 i hl hh
private theorem checked784_800 (i : Nat) (hl : 784 ≤ i) (hh : i < 800) :
    checkRoot i = true :=
  replay_split checked784_792 checked792_800 i hl hh
private theorem checked768_800 (i : Nat) (hl : 768 ≤ i) (hh : i < 800) :
    checkRoot i = true :=
  replay_split checked768_784 checked784_800 i hl hh
private theorem checked800_804 (i : Nat) (hl : 800 ≤ i) (hh : i < 804) :
    checkRoot i = true :=
  checkBlock_sound (start := 800) (count := 4) rfl i hl hh
private theorem checked804_808 (i : Nat) (hl : 804 ≤ i) (hh : i < 808) :
    checkRoot i = true :=
  checkBlock_sound (start := 804) (count := 4) rfl i hl hh
private theorem checked800_808 (i : Nat) (hl : 800 ≤ i) (hh : i < 808) :
    checkRoot i = true :=
  replay_split checked800_804 checked804_808 i hl hh
private theorem checked808_812 (i : Nat) (hl : 808 ≤ i) (hh : i < 812) :
    checkRoot i = true :=
  checkBlock_sound (start := 808) (count := 4) rfl i hl hh
private theorem checked812_816 (i : Nat) (hl : 812 ≤ i) (hh : i < 816) :
    checkRoot i = true :=
  checkBlock_sound (start := 812) (count := 4) rfl i hl hh
private theorem checked808_816 (i : Nat) (hl : 808 ≤ i) (hh : i < 816) :
    checkRoot i = true :=
  replay_split checked808_812 checked812_816 i hl hh
private theorem checked800_816 (i : Nat) (hl : 800 ≤ i) (hh : i < 816) :
    checkRoot i = true :=
  replay_split checked800_808 checked808_816 i hl hh
private theorem checked816_820 (i : Nat) (hl : 816 ≤ i) (hh : i < 820) :
    checkRoot i = true :=
  checkBlock_sound (start := 816) (count := 4) rfl i hl hh
private theorem checked820_824 (i : Nat) (hl : 820 ≤ i) (hh : i < 824) :
    checkRoot i = true :=
  checkBlock_sound (start := 820) (count := 4) rfl i hl hh
private theorem checked816_824 (i : Nat) (hl : 816 ≤ i) (hh : i < 824) :
    checkRoot i = true :=
  replay_split checked816_820 checked820_824 i hl hh
private theorem checked824_828 (i : Nat) (hl : 824 ≤ i) (hh : i < 828) :
    checkRoot i = true :=
  checkBlock_sound (start := 824) (count := 4) rfl i hl hh
private theorem checked828_832 (i : Nat) (hl : 828 ≤ i) (hh : i < 832) :
    checkRoot i = true :=
  checkBlock_sound (start := 828) (count := 4) rfl i hl hh
private theorem checked824_832 (i : Nat) (hl : 824 ≤ i) (hh : i < 832) :
    checkRoot i = true :=
  replay_split checked824_828 checked828_832 i hl hh
private theorem checked816_832 (i : Nat) (hl : 816 ≤ i) (hh : i < 832) :
    checkRoot i = true :=
  replay_split checked816_824 checked824_832 i hl hh
private theorem checked800_832 (i : Nat) (hl : 800 ≤ i) (hh : i < 832) :
    checkRoot i = true :=
  replay_split checked800_816 checked816_832 i hl hh
private theorem checked768_832 (i : Nat) (hl : 768 ≤ i) (hh : i < 832) :
    checkRoot i = true :=
  replay_split checked768_800 checked800_832 i hl hh
private theorem checked832_836 (i : Nat) (hl : 832 ≤ i) (hh : i < 836) :
    checkRoot i = true :=
  checkBlock_sound (start := 832) (count := 4) rfl i hl hh
private theorem checked836_840 (i : Nat) (hl : 836 ≤ i) (hh : i < 840) :
    checkRoot i = true :=
  checkBlock_sound (start := 836) (count := 4) rfl i hl hh
private theorem checked832_840 (i : Nat) (hl : 832 ≤ i) (hh : i < 840) :
    checkRoot i = true :=
  replay_split checked832_836 checked836_840 i hl hh
private theorem checked840_844 (i : Nat) (hl : 840 ≤ i) (hh : i < 844) :
    checkRoot i = true :=
  checkBlock_sound (start := 840) (count := 4) rfl i hl hh
private theorem checked844_848 (i : Nat) (hl : 844 ≤ i) (hh : i < 848) :
    checkRoot i = true :=
  checkBlock_sound (start := 844) (count := 4) rfl i hl hh
private theorem checked840_848 (i : Nat) (hl : 840 ≤ i) (hh : i < 848) :
    checkRoot i = true :=
  replay_split checked840_844 checked844_848 i hl hh
private theorem checked832_848 (i : Nat) (hl : 832 ≤ i) (hh : i < 848) :
    checkRoot i = true :=
  replay_split checked832_840 checked840_848 i hl hh
private theorem checked848_852 (i : Nat) (hl : 848 ≤ i) (hh : i < 852) :
    checkRoot i = true :=
  checkBlock_sound (start := 848) (count := 4) rfl i hl hh
private theorem checked852_856 (i : Nat) (hl : 852 ≤ i) (hh : i < 856) :
    checkRoot i = true :=
  checkBlock_sound (start := 852) (count := 4) rfl i hl hh
private theorem checked848_856 (i : Nat) (hl : 848 ≤ i) (hh : i < 856) :
    checkRoot i = true :=
  replay_split checked848_852 checked852_856 i hl hh
private theorem checked856_860 (i : Nat) (hl : 856 ≤ i) (hh : i < 860) :
    checkRoot i = true :=
  checkBlock_sound (start := 856) (count := 4) rfl i hl hh
private theorem checked860_864 (i : Nat) (hl : 860 ≤ i) (hh : i < 864) :
    checkRoot i = true :=
  checkBlock_sound (start := 860) (count := 4) rfl i hl hh
private theorem checked856_864 (i : Nat) (hl : 856 ≤ i) (hh : i < 864) :
    checkRoot i = true :=
  replay_split checked856_860 checked860_864 i hl hh
private theorem checked848_864 (i : Nat) (hl : 848 ≤ i) (hh : i < 864) :
    checkRoot i = true :=
  replay_split checked848_856 checked856_864 i hl hh
private theorem checked832_864 (i : Nat) (hl : 832 ≤ i) (hh : i < 864) :
    checkRoot i = true :=
  replay_split checked832_848 checked848_864 i hl hh
private theorem checked864_868 (i : Nat) (hl : 864 ≤ i) (hh : i < 868) :
    checkRoot i = true :=
  checkBlock_sound (start := 864) (count := 4) rfl i hl hh
private theorem checked868_872 (i : Nat) (hl : 868 ≤ i) (hh : i < 872) :
    checkRoot i = true :=
  checkBlock_sound (start := 868) (count := 4) rfl i hl hh
private theorem checked864_872 (i : Nat) (hl : 864 ≤ i) (hh : i < 872) :
    checkRoot i = true :=
  replay_split checked864_868 checked868_872 i hl hh
private theorem checked872_876 (i : Nat) (hl : 872 ≤ i) (hh : i < 876) :
    checkRoot i = true :=
  checkBlock_sound (start := 872) (count := 4) rfl i hl hh
private theorem checked876_880 (i : Nat) (hl : 876 ≤ i) (hh : i < 880) :
    checkRoot i = true :=
  checkBlock_sound (start := 876) (count := 4) rfl i hl hh
private theorem checked872_880 (i : Nat) (hl : 872 ≤ i) (hh : i < 880) :
    checkRoot i = true :=
  replay_split checked872_876 checked876_880 i hl hh
private theorem checked864_880 (i : Nat) (hl : 864 ≤ i) (hh : i < 880) :
    checkRoot i = true :=
  replay_split checked864_872 checked872_880 i hl hh
private theorem checked880_884 (i : Nat) (hl : 880 ≤ i) (hh : i < 884) :
    checkRoot i = true :=
  checkBlock_sound (start := 880) (count := 4) rfl i hl hh
private theorem checked884_888 (i : Nat) (hl : 884 ≤ i) (hh : i < 888) :
    checkRoot i = true :=
  checkBlock_sound (start := 884) (count := 4) rfl i hl hh
private theorem checked880_888 (i : Nat) (hl : 880 ≤ i) (hh : i < 888) :
    checkRoot i = true :=
  replay_split checked880_884 checked884_888 i hl hh
private theorem checked888_892 (i : Nat) (hl : 888 ≤ i) (hh : i < 892) :
    checkRoot i = true :=
  checkBlock_sound (start := 888) (count := 4) rfl i hl hh
private theorem checked892_896 (i : Nat) (hl : 892 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  checkBlock_sound (start := 892) (count := 4) rfl i hl hh
private theorem checked888_896 (i : Nat) (hl : 888 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  replay_split checked888_892 checked892_896 i hl hh
private theorem checked880_896 (i : Nat) (hl : 880 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  replay_split checked880_888 checked888_896 i hl hh
private theorem checked864_896 (i : Nat) (hl : 864 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  replay_split checked864_880 checked880_896 i hl hh
private theorem checked832_896 (i : Nat) (hl : 832 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  replay_split checked832_864 checked864_896 i hl hh
private theorem checked768_896 (i : Nat) (hl : 768 ≤ i) (hh : i < 896) :
    checkRoot i = true :=
  replay_split checked768_832 checked832_896 i hl hh

theorem covered (i : Nat) (hl : 768 ≤ i)
    (hh : i < 896) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked768_896 i hl hh)

set_option linter.style.longLine.maxLineLength 329

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0768
