/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0768
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0768.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0768

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1800), (1, leaf 1801)],
  branch [(0, leaf 1810), (1, leaf 1811)],
  branch [(0, leaf 1802), (1, leaf 1803)],
  branch [(0, leaf 1806), (1, leaf 1807)],
  branch [(0, leaf 1800), (1, leaf 1801)],
  branch [(0, leaf 1804), (1, leaf 1805)],
  branch [(0, leaf 1806), (1, leaf 1807)],
  branch [(0, leaf 1800), (1, leaf 1801)],
  branch [(0, leaf 1812), (1, leaf 1813)],
  branch [(0, leaf 1802), (1, leaf 1803)],
  branch [(0, leaf 1800), (1, leaf 1801)],
  branch [(0, leaf 1814), (128, branch [(0, leaf 1059), (1, leaf 1060)]), (129, leaf 1815), (130, leaf 1816), (131, leaf 1817), (132, leaf 1818), (136, leaf 1819), (144, leaf 1820), (160, branch [(0, leaf 1059), (1, leaf 1060)]), (192, branch [(0, leaf 1059), (1, leaf 1060)]), (224, branch [(0, leaf 1059), (1, leaf 1060)])],
  branch [(0, leaf 1821), (1, leaf 1822), (3, leaf 1823), (7, leaf 1824), (15, leaf 1825), (31, leaf 1826)],
  branch [(0, leaf 1827), (1, leaf 1828)],
  branch [(0, leaf 1829), (1, leaf 1830), (3, leaf 1831), (7, leaf 1832), (15, leaf 1833), (31, leaf 1834)],
  branch [(0, leaf 1835), (1, leaf 1836), (3, leaf 1837), (7, leaf 1838), (15, leaf 1839), (31, leaf 1840)],
  branch [(0, leaf 1841), (1, leaf 1842)],
  branch [(0, leaf 1843), (1, leaf 1844), (3, leaf 1845), (7, leaf 1846), (15, leaf 1847), (31, leaf 1826)],
  branch [(0, leaf 1827), (1, leaf 1828)],
  branch [(0, leaf 1848), (1, leaf 1849)],
  branch [(0, leaf 1821), (1, leaf 1822), (3, leaf 1823), (7, leaf 1824), (15, leaf 1825), (31, leaf 1826)],
  branch [(0, leaf 1827), (1, leaf 1828)],
  branch [(0, leaf 1785), (1, leaf 1786)],
  branch [(0, leaf 1841), (1, leaf 1842)],
  branch [(0, leaf 1850), (1, leaf 1851), (2, leaf 1852), (3, leaf 1853), (7, leaf 1854), (15, leaf 1855), (31, leaf 1826)],
  branch [(0, leaf 1827), (1, leaf 1828)],
  branch [(0, leaf 1848), (1, leaf 1849)],
  branch [(0, leaf 1856), (128, branch [(0, leaf 1061), (1, leaf 1062)]), (129, leaf 1857), (130, leaf 1858), (131, leaf 1859), (132, leaf 1860), (136, leaf 1861), (144, leaf 1862), (160, branch [(0, leaf 1061), (1, leaf 1062)]), (192, branch [(0, leaf 1061), (1, leaf 1062)]), (224, branch [(0, leaf 1061), (1, leaf 1062)])],
  branch [(0, leaf 1863), (1, leaf 1864)],
  branch [(0, leaf 1865), (1, leaf 1866)],
  branch [(0, leaf 1867), (1, leaf 1868)],
  branch [(0, leaf 1869), (1, leaf 1870)],
  branch [(0, leaf 1865), (1, leaf 1866)],
  branch [(0, leaf 1867), (1, leaf 1868)],
  branch [(0, leaf 1867), (1, leaf 1871)],
  branch [(0, leaf 1872), (1, leaf 1873)],
  branch [(0, leaf 1874), (1, leaf 1875)],
  branch [(0, leaf 1863), (1, leaf 1864)],
  branch [(0, leaf 1865), (1, leaf 1866)],
  branch [(0, leaf 1867), (1, leaf 1868)],
  branch [(0, leaf 1863), (1, leaf 1864)],
  branch [(0, leaf 1865), (1, leaf 1866)],
  branch [(0, leaf 1867), (1, leaf 1868)],
  branch [(0, leaf 1869), (1, leaf 1870)],
  branch [(0, leaf 1876), (1, leaf 1875)],
  branch [(0, leaf 1874), (1, leaf 1875)],
  branch [(0, leaf 1863), (1, leaf 1864)],
  branch [(0, leaf 1865), (1, leaf 1866)],
  branch [(0, leaf 1867), (1, leaf 1868)],
  branch [(0, leaf 1877), (128, branch [(0, leaf 1063), (1, leaf 1064)]), (129, leaf 1875), (130, leaf 1878), (132, leaf 1879), (136, leaf 1880), (144, leaf 1799), (160, branch [(0, leaf 1063), (1, leaf 1064)]), (192, branch [(0, leaf 1063), (1, leaf 1064)]), (224, branch [(0, leaf 1063), (1, leaf 1064)])],
  branch [(0, leaf 1699), (1, leaf 1700)],
  branch [(0, leaf 1701), (1, leaf 1702), (3, leaf 1703), (7, leaf 1881), (15, leaf 1882), (31, leaf 1682)],
  branch [(0, leaf 1883), (1, leaf 1884), (3, leaf 1885), (7, leaf 1886), (39, leaf 1887), (103, leaf 1888), (231, branch [(0, leaf 1065), (1, leaf 1066), (3, leaf 1067), (7, leaf 1068), (39, leaf 1069), (103, leaf 1070), (231, leaf 1071), (487, branch [(0, leaf 272), (1, leaf 273)]), (495, leaf 1072), (503, leaf 1073)]), (239,
    branch [(0, leaf 1065), (1, leaf 1074)]), (247, branch [(0, leaf 1065), (1, leaf 1075)]), (255, leaf 1676)],
  branch [(0, leaf 1713), (1, leaf 1714)],
  branch [(0, leaf 1889), (1, leaf 1890), (2, leaf 1891), (3, leaf 1892), (7, leaf 1893), (39, leaf 1894), (103, leaf 1895), (231, branch [(0, leaf 1076), (1, leaf 1077)]), (239, branch [(0, leaf 1076), (1, leaf 1077)]), (247, leaf 1682)],
  branch [(0, leaf 1683), (1, leaf 1684)],
  branch [(0, leaf 1896), (128, branch [(0, leaf 1055), (1, leaf 1056)]), (129, leaf 1722), (130, leaf 1723), (131, leaf 1724), (132, leaf 1725), (135, leaf 1726), (136, leaf 1727), (143, leaf 1897), (144, leaf 1729), (160, branch [(0, leaf 1055), (1, leaf 1056)]), (192, branch [(0, leaf 1055), (1, leaf 1056)]), (224, branch
    [(0, leaf 1055), (1, leaf 1056)])],
  branch [(0, leaf 1777), (1, leaf 1778)],
  branch [(0, leaf 1779), (1, leaf 1780), (3, leaf 1781), (7, leaf 1782), (15, leaf 1783), (31, leaf 1735)],
  branch [(0, leaf 1736), (1, leaf 1737)],
  branch [(0, leaf 1784), (1, leaf 1759)],
  branch [(0, leaf 1738), (1, leaf 1739)],
  branch [(0, leaf 1740), (1, leaf 1741), (3, leaf 1742), (7, leaf 1743), (15, leaf 1744), (31, leaf 1745)],
  branch [(0, leaf 1752), (1, leaf 1753), (3, leaf 1754), (7, leaf 1755), (15, leaf 1756), (31, leaf 1757)],
  branch [(0, leaf 1758), (1, leaf 1759)],
  branch [(0, leaf 1785), (1, leaf 1786)],
  branch [(0, leaf 1787), (1, leaf 1898), (2, leaf 1899), (3, leaf 1900), (7, leaf 1901), (15, leaf 1902), (31, leaf 1735)],
  branch [(0, leaf 1736), (1, leaf 1737)],
  branch [(0, leaf 1738), (1, leaf 1739)],
  branch [(0, leaf 1793), (128, branch [(0, leaf 1057), (1, leaf 1058)]), (129, leaf 1794), (130, leaf 1795), (131, leaf 1903), (132, leaf 1797), (136, leaf 1798), (144, leaf 1799), (160, branch [(0, leaf 1057), (1, leaf 1058)]), (192, branch [(0, leaf 1057), (1, leaf 1058)]), (224, branch [(0, leaf 1057), (1, leaf 1058)])],
  branch [(0, leaf 1810), (1, leaf 1811)],
  branch [(0, leaf 1802), (1, leaf 1803)],
  branch [(0, leaf 1806), (1, leaf 1807)],
  branch [(0, leaf 1800), (1, leaf 1801)],
  branch [(0, leaf 1804), (1, leaf 1805)],
  branch [(0, leaf 1806), (1, leaf 1807)],
  branch [(0, leaf 1800), (1, leaf 1801)],
  branch [(0, leaf 1812), (1, leaf 1813)],
  branch [(0, leaf 1802), (1, leaf 1803)],
  branch [(0, leaf 1800), (1, leaf 1801)],
  branch [(0, leaf 1814), (128, branch [(0, leaf 1059), (1, leaf 1060)]), (129, leaf 1815), (130, leaf 1816), (131, leaf 1904), (132, leaf 1818), (136, leaf 1819), (144, leaf 1820), (160, branch [(0, leaf 1059), (1, leaf 1060)]), (192, branch [(0, leaf 1059), (1, leaf 1060)]), (224, branch [(0, leaf 1059), (1, leaf 1060)])],
  branch [(0, leaf 1905), (1, leaf 1906)],
  branch [(0, leaf 1876), (1, leaf 1906)],
  branch [(0, leaf 1905), (1, leaf 1906)],
  branch [(0, leaf 1907), (128, branch [(0, leaf 1078), (1, leaf 1079)]), (129, leaf 1906), (130, leaf 1908), (132, leaf 1909), (136, leaf 1910), (144, leaf 1911), (160, branch [(0, leaf 1078), (1, leaf 1079)]), (192, branch [(0, leaf 1078), (1, leaf 1079)]), (224, branch [(0, leaf 1078), (1, leaf 1079)])],
  branch [(0, leaf 1841), (1, leaf 1842)],
  branch [(0, leaf 1785), (1, leaf 1786)],
  branch [(0, leaf 1841), (1, leaf 1842)],
  branch [(0, leaf 1912), (1, leaf 1913), (3, leaf 1914), (7, leaf 1915), (39, leaf 1916), (64, leaf 1917), (103, leaf 1918), (231, branch [(0, leaf 1080), (1, leaf 1081)]), (239, branch [(0, leaf 1080), (1, leaf 1081)]), (247, leaf 1826)],
  branch [(0, leaf 1827), (1, leaf 1828)],
  branch [(0, leaf 1856), (128, branch [(0, leaf 1061), (1, leaf 1062)]), (129, leaf 1857), (130, leaf 1858), (131, leaf 1919), (132, leaf 1860), (136, leaf 1861), (144, leaf 1862), (160, branch [(0, leaf 1061), (1, leaf 1062)]), (192, branch [(0, leaf 1061), (1, leaf 1062)]), (224, branch [(0, leaf 1061), (1, leaf 1062)])],
  branch [(0, leaf 1874), (1, leaf 1875)],
  branch [(0, leaf 1876), (1, leaf 1875)],
  branch [(0, leaf 1874), (1, leaf 1875)],
  branch [(0, leaf 1863), (1, leaf 1864)],
  branch [(0, leaf 1865), (1, leaf 1866)],
  branch [(0, leaf 1867), (1, leaf 1868)],
  branch [(0, leaf 1877), (128, branch [(0, leaf 1063), (1, leaf 1064)]), (129, leaf 1875), (130, leaf 1878), (132, leaf 1879), (136, leaf 1880), (144, leaf 1799), (160, branch [(0, leaf 1063), (1, leaf 1064)]), (192, branch [(0, leaf 1063), (1, leaf 1064)]), (224, branch [(0, leaf 1063), (1, leaf 1064)])],
  branch [(0, leaf 1876), (1, leaf 1906)],
  branch [(0, leaf 1920), (1, leaf 1906), (64, branch [(0, leaf 1082), (1, leaf 1079)]), (66, leaf 1908), (68, leaf 1909), (72, leaf 1921), (80, leaf 1922), (96, branch [(0, leaf 1082), (1, leaf 1079)]), (128, branch [(0, leaf 1083), (1, leaf 1079)]), (136, leaf 1923), (144, leaf 1924), (160, branch [(0, leaf 1083), (1, leaf
    1079)]), (192, branch [(0, leaf 1084), (64, leaf 1085), (192, branch [(0, leaf 274), (1, leaf 275)]), (193, leaf 1079), (194, leaf 1086), (196, leaf 1087), (200, leaf 1088), (208, leaf 1089), (224, branch [(0, leaf 274), (1, leaf 275)]), (448, leaf 1090)]), (200, leaf 1925), (208, leaf 1926), (224, branch [(0, leaf 1084),
    (64, leaf 1085), (192, branch [(0, leaf 274), (1, leaf 275)]), (193, leaf 1079), (194, leaf 1086), (196, leaf 1087), (200, leaf 1091), (208, leaf 1092), (224, branch [(0, leaf 274), (1, leaf 275)]), (448, leaf 1093)])],
  branch [(0, leaf 1927), (1, leaf 1928), (3, leaf 1929), (7, leaf 1930), (15, leaf 1931), (31, leaf 1932)],
  branch [(0, leaf 1933), (1, leaf 1934)],
  branch [(0, leaf 1935), (1, leaf 1936)],
  branch [(0, leaf 1937), (1, leaf 1938), (3, leaf 1939), (7, leaf 1940), (15, leaf 1941), (31, leaf 1932)],
  branch [(0, leaf 1942), (1, leaf 1943), (3, leaf 1944), (7, leaf 1945), (15, leaf 1946), (31, leaf 1947)],
  branch [(0, leaf 1948), (1, leaf 1949)],
  branch [(0, leaf 1950), (1, leaf 1951)],
  branch [(0, leaf 1952), (1, leaf 1953), (2, leaf 1954), (3, leaf 1955), (7, leaf 1956), (15, leaf 1957), (31, leaf 1932)],
  branch [(0, leaf 1933), (1, leaf 1934)],
  branch [(0, leaf 1958), (128, branch [(0, leaf 1094), (1, leaf 1095)]), (129, leaf 1959), (130, leaf 1960), (131, leaf 1961), (132, leaf 1962), (136, leaf 1963), (144, leaf 1964), (160, branch [(0, leaf 1094), (1, leaf 1095)]), (192, branch [(0, leaf 1094), (1, leaf 1095)]), (224, branch [(0, leaf 1094), (1, leaf 1095)])],
  branch [(0, leaf 1965), (1, leaf 1966)],
  branch [(0, leaf 1967), (1, leaf 1968)],
  branch [(0, leaf 1969), (1, leaf 1970)],
  branch [(0, leaf 1971), (1, leaf 1972)],
  branch [(0, leaf 1965), (1, leaf 1966)],
  branch [(0, leaf 1971), (1, leaf 1972)],
  branch [(0, leaf 1965), (1, leaf 1966)],
  branch [(0, leaf 1973), (1, leaf 1974)],
  branch [(0, leaf 1975), (1, leaf 1968)],
  branch [(0, leaf 1969), (1, leaf 1970)],
  branch [(0, leaf 1965), (1, leaf 1966)],
  branch [(0, leaf 1976), (128, branch [(0, leaf 1096), (1, leaf 1097)]), (129, leaf 1968), (130, leaf 1977), (132, leaf 1978), (136, leaf 1979), (144, leaf 1980), (160, branch [(0, leaf 1096), (1, leaf 1097)]), (192, branch [(0, leaf 1096), (1, leaf 1097)]), (224, branch [(0, leaf 1096), (1, leaf 1097)])],
  branch [(0, leaf 1981), (1, leaf 1982)],
  branch [(0, leaf 1983), (1, leaf 1984)],
  branch [(0, leaf 1985), (1, leaf 1986)],
  branch [(0, leaf 1987), (1, leaf 1982)],
  branch [(0, leaf 1981), (1, leaf 1982)],
  branch [(0, leaf 1988), (128, branch [(0, leaf 1098), (1, leaf 1099)]), (129, leaf 1982), (130, leaf 1989), (132, leaf 1990), (136, leaf 1979), (144, leaf 1991), (160, branch [(0, leaf 1098), (1, leaf 1099)]), (192, branch [(0, leaf 1098), (1, leaf 1099)]), (224, branch [(0, leaf 1098), (1, leaf 1099)])]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 768 ≤ i)
    (hh : i < 896) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked768_896 i hl hh)

set_option linter.style.longLine.maxLineLength 329

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0768
