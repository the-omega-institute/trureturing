/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0896
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target55/RootChecks/Block0/Roots0896.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0896

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1912), (1, leaf 1913)],
  branch [(0, leaf 1954), (32, leaf 1955), (64, leaf 1956), (96, leaf 1957), (224, branch [(0, leaf 1154), (1, leaf 1155)]), (225, branch [(0, leaf 1156), (1, leaf 1157)]), (226, branch [(0, leaf 1158), (1, leaf 1159)]), (227, branch [(0,
    leaf 1160), (1, leaf 1161)]), (228, branch [(0, leaf 1162), (1, leaf 1163)]), (229, branch [(0, leaf 1156), (1, leaf 1157)]), (230, branch [(0, leaf 1164), (1, leaf 1159)]), (231, branch [(0, leaf 1165), (1, leaf 1161)]), (232, branch
    [(0, leaf 1166), (1, leaf 1167)]), (233, branch [(0, leaf 1156), (1, leaf 1157)]), (234, branch [(0, leaf 1158), (1, leaf 1159)]), (235, branch [(0, leaf 1160), (1, leaf 1161)]), (236, branch [(0, leaf 1162), (1, leaf 1163)]), (237,
    branch [(0, leaf 1156), (1, leaf 1157)]), (238, branch [(0, leaf 1168), (2, leaf 1169)]), (239, branch [(0, leaf 1170), (32, leaf 1171)]), (240, leaf 1958), (241, leaf 1959)],
  branch [(0, leaf 1895), (1, leaf 1896)],
  branch [(0, leaf 1920), (128, branch [(0, leaf 1172), (1, leaf 1149)]), (129, leaf 1921), (130, leaf 1922), (131, leaf 1923), (132, leaf 1924), (136, leaf 1925), (144, leaf 1926), (160, branch [(0, leaf 1172), (1, leaf 1149)]), (192,
    branch [(0, leaf 1172), (1, leaf 1149)]), (224, branch [(0, leaf 1172), (1, leaf 1149)])],
  branch [(0, leaf 1937), (1, leaf 1930)],
  branch [(0, leaf 1927), (1, leaf 1928)],
  branch [(0, leaf 1938), (128, branch [(0, leaf 1150), (1, leaf 1151)]), (129, leaf 1930), (130, leaf 1939), (132, leaf 1940), (136, leaf 1941), (144, leaf 1942), (160, branch [(0, leaf 1150), (1, leaf 1151)]), (192, branch [(0, leaf
    1150), (1, leaf 1151)]), (224, branch [(0, leaf 1150), (1, leaf 1151)])],
  branch [(0, leaf 1960), (64, branch [(0, leaf 1173), (1, leaf 1153)]), (65, leaf 1944), (66, leaf 1951), (68, leaf 1952), (72, leaf 1941), (80, leaf 1953), (96, branch [(0, leaf 1173), (1, leaf 1153)]), (128, branch [(0, leaf 1174), (1,
    leaf 1153)]), (160, branch [(0, leaf 1174), (1, leaf 1153)]), (192, branch [(0, leaf 1175), (64, leaf 1176), (192, branch [(0, leaf 295), (1, leaf 296)]), (193, leaf 1153), (194, leaf 1177), (196, leaf 1178), (200, leaf 1179), (208,
    leaf 1180), (224, branch [(0, leaf 295), (1, leaf 296)]), (448, leaf 1181)]), (224, branch [(0, leaf 1175), (64, leaf 1176), (192, branch [(0, leaf 295), (1, leaf 296)]), (193, leaf 1153), (194, leaf 1177), (196, leaf 1178), (200, leaf
    1179), (208, leaf 1180), (224, branch [(0, leaf 295), (1, leaf 296)]), (448, leaf 1181)])],
  branch [(0, leaf 1961), (1, leaf 1962)],
  branch [(0, leaf 1963), (1, leaf 1964)],
  branch [(0, leaf 1965), (1, leaf 1966)],
  branch [(0, leaf 1967), (1, leaf 1968), (3, leaf 1969), (128, branch [(0, leaf 1182), (1, leaf 1183)]), (130, leaf 1970), (132, leaf 1971), (136, leaf 1972), (144, leaf 1973), (160, branch [(0, leaf 1182), (1, leaf 1183)]), (192, branch
    [(0, leaf 1182), (1, leaf 1183)]), (224, branch [(0, leaf 1182), (1, leaf 1183)])],
  branch [(0, branch [(0, leaf 1184), (1, leaf 1185)]), (1, leaf 1974), (2, leaf 1970), (4, leaf 1975), (8, leaf 1976), (16, leaf 1977), (32, branch [(0, leaf 1186), (1, leaf 1185)]), (64, branch [(0, leaf 1187), (1, leaf 1185)]), (96,
    branch [(0, leaf 1188), (32, leaf 1189), (96, branch [(0, leaf 297), (1, leaf 298)]), (97, leaf 1185), (98, leaf 1190), (100, leaf 1191), (104, leaf 1192), (112, leaf 1193), (224, branch [(0, leaf 297), (1, leaf 298)]), (352, leaf
    1194)]), (128, branch [(0, leaf 1184), (1, leaf 1185)]), (160, branch [(0, leaf 1195), (32, leaf 1196), (160, branch [(0, leaf 299), (1, leaf 298)]), (161, leaf 1185), (162, leaf 1190), (164, leaf 1191), (168, leaf 1192), (176, leaf
    1193), (224, branch [(0, leaf 299), (1, leaf 298)]), (416, leaf 1194)]), (192, branch [(0, leaf 1197), (64, leaf 1198), (192, branch [(0, leaf 300), (1, leaf 298)]), (193, leaf 1185), (194, leaf 1190), (196, leaf 1191), (200, leaf
    1192), (208, leaf 1193), (224, branch [(0, leaf 300), (1, leaf 298)]), (448, leaf 1194)]), (224, branch [(0, leaf 1199), (32, leaf 1200), (64, leaf 1201), (96, branch [(0, leaf 301), (1, leaf 298)]), (97, leaf 1185), (98, leaf 1190),
    (100, leaf 1191), (104, leaf 1192), (112, leaf 1193), (160, branch [(0, leaf 302), (1, leaf 298)]), (192, branch [(0, leaf 303), (1, leaf 298)]), (224, branch [(0, leaf 304), (32, leaf 305), (96, leaf 306), (224, branch [(0, leaf 15),
    (1, leaf 16)]), (225, leaf 298), (226, leaf 307), (228, leaf 308), (232, leaf 309), (240, leaf 310), (480, leaf 311), (736, leaf 312)]), (352, leaf 1194)])],
  branch [(0, leaf 1978), (1, leaf 1979), (3, leaf 1980), (7, leaf 1981), (15, leaf 1982), (31, leaf 1983), (63, leaf 1984), (127, leaf 1985), (255, branch [(0, leaf 1202), (1, leaf 1203)])],
  branch [(0, leaf 1986), (1, leaf 1987), (3, leaf 1988), (7, leaf 1989), (15, leaf 1990)],
  branch [(0, leaf 1991), (1, leaf 1992), (3, leaf 1993)],
  branch [(0, leaf 1991), (1, leaf 1992), (3, leaf 1994), (7, leaf 1995), (15, leaf 1996)],
  branch [(0, leaf 1997), (1, leaf 1998), (3, leaf 1999), (7, leaf 2000), (15, leaf 2001)],
  branch [(0, leaf 2002), (1, leaf 2003)],
  branch [(0, leaf 1986), (1, leaf 1987), (3, leaf 1988), (7, leaf 1989), (15, leaf 1990)],
  branch [(0, leaf 1991), (1, leaf 1992), (3, leaf 1993)],
  branch [(0, leaf 2004), (1, leaf 2005)],
  branch [(0, leaf 2006), (1, leaf 2007), (3, leaf 2008), (7, leaf 2009), (15, leaf 2001)],
  branch [(0, leaf 2010), (1, leaf 2003)],
  branch [(0, leaf 1986), (1, leaf 1987), (3, leaf 1988), (7, leaf 1989), (15, leaf 1990)],
  branch [(0, leaf 2011), (1, leaf 2012)],
  branch [(0, leaf 2013), (1, leaf 2014), (3, leaf 2015), (7, leaf 2016), (15, leaf 2001)],
  branch [(0, leaf 2017), (1, leaf 2003)],
  branch [(0, leaf 2018), (1, leaf 2019), (2, leaf 2020)],
  branch [(0, leaf 2021), (1, leaf 2022), (2, leaf 2023), (3, leaf 2024), (7, leaf 2025), (15, leaf 2001)],
  branch [(0, leaf 2026), (1, leaf 2027), (3, leaf 2028), (7, leaf 2029), (15, leaf 2030), (31, leaf 2031), (63, leaf 2032), (127, leaf 2033), (128, branch [(0, leaf 1204), (1, leaf 1205)]), (130, leaf 2034), (132, leaf 2035), (136, branch
    [(0, leaf 1204), (1, leaf 1205)]), (144, leaf 2036), (160, leaf 2037), (192, leaf 2038), (255, leaf 2039)],
  branch [(0, leaf 2040), (1, leaf 2041), (3, leaf 2042), (7, leaf 2043), (15, leaf 2044)],
  branch [(0, leaf 2045), (1, leaf 2046)],
  branch [(0, leaf 2047), (1, leaf 2048), (3, leaf 2049), (7, leaf 2050), (15, leaf 2051)],
  branch [(0, leaf 2045), (1, leaf 2052), (3, leaf 2053), (7, leaf 2054), (15, leaf 2044)],
  branch [(0, leaf 2055), (1, leaf 2056), (3, leaf 2057), (7, leaf 2058), (15, leaf 2059)],
  branch [(0, leaf 2060), (1, leaf 2061)],
  branch [(0, leaf 2062), (1, leaf 2063)],
  branch [(0, leaf 2064), (1, leaf 2046)],
  branch [(0, leaf 2065), (1, leaf 2066), (3, leaf 2067), (7, leaf 2068), (15, leaf 2069)],
  branch [(0, leaf 2070), (1, leaf 2071), (3, leaf 2072), (7, leaf 2073), (15, leaf 2074)],
  branch [(0, leaf 2040), (1, leaf 2041), (3, leaf 2042), (7, leaf 2043), (15, leaf 2044)],
  branch [(0, leaf 2047), (1, leaf 2075)],
  branch [(0, leaf 2065), (1, leaf 2066), (3, leaf 2067), (7, leaf 2068), (15, leaf 2069)],
  branch [(0, leaf 2040), (1, leaf 2041), (3, leaf 2042), (7, leaf 2043), (15, leaf 2044)],
  branch [(0, leaf 2045), (1, leaf 2046)],
  branch [(0, leaf 2065), (1, leaf 2066), (3, leaf 2067), (7, leaf 2068), (15, leaf 2069)],
  branch [(0, leaf 2070), (1, leaf 2071), (3, leaf 2072), (7, leaf 2073), (15, leaf 2074)],
  branch [(0, leaf 2076), (1, leaf 2077)],
  branch [(0, leaf 2078), (1, leaf 2079)],
  branch [(0, leaf 2080), (1, leaf 2081), (3, leaf 2082), (7, leaf 2083), (15, leaf 2059)],
  branch [(0, leaf 2084), (1, leaf 2061)],
  branch [(0, leaf 2062), (1, leaf 2063)],
  branch [(0, leaf 2064), (1, leaf 2046)],
  branch [(0, leaf 2055), (1, leaf 2056), (3, leaf 2057), (7, leaf 2058), (15, leaf 2059)],
  branch [(0, leaf 2060), (1, leaf 2061)],
  branch [(0, leaf 2064), (1, leaf 2046)],
  branch [(0, leaf 2065), (1, leaf 2066), (3, leaf 2067), (7, leaf 2068), (15, leaf 2069)],
  branch [(0, leaf 2040), (1, leaf 2041), (3, leaf 2042), (7, leaf 2043), (15, leaf 2044)],
  branch [(0, leaf 2055), (1, leaf 2056), (3, leaf 2057), (7, leaf 2058), (15, leaf 2059)],
  branch [(0, leaf 2060), (1, leaf 2061)],
  branch [(0, leaf 2062), (1, leaf 2063)],
  branch [(0, leaf 2070), (1, leaf 2071), (3, leaf 2072), (7, leaf 2073), (15, leaf 2074)],
  branch [(0, leaf 2065), (1, leaf 2066), (3, leaf 2067), (7, leaf 2068), (15, leaf 2069)],
  branch [(0, leaf 2085), (1, leaf 2086)],
  branch [(0, leaf 2078), (1, leaf 2079)],
  branch [(0, leaf 2087), (1, leaf 2088), (3, leaf 2089), (7, leaf 2090), (15, leaf 2059)],
  branch [(0, leaf 2084), (1, leaf 2061)],
  branch [(0, leaf 2064), (1, leaf 2046)],
  branch [(0, leaf 2078), (1, leaf 2079)],
  branch [(0, leaf 2080), (1, leaf 2081), (3, leaf 2082), (7, leaf 2083), (15, leaf 2059)],
  branch [(0, leaf 2062), (1, leaf 2063)],
  branch [(0, leaf 2055), (1, leaf 2056), (3, leaf 2057), (7, leaf 2058), (15, leaf 2059)],
  branch [(0, leaf 2060), (1, leaf 2061)],
  branch [(0, leaf 2091), (1, leaf 2092)],
  branch [(0, leaf 2085), (1, leaf 2086)],
  branch [(0, leaf 2078), (1, leaf 2079)],
  branch [(0, leaf 2093), (1, leaf 2094), (2, leaf 2095), (3, leaf 2096), (7, leaf 2097), (15, leaf 2059)],
  branch [(0, leaf 2098), (128, leaf 2099), (129, leaf 2100), (131, leaf 2101), (135, leaf 2102)],
  branch [(0, leaf 2103), (1, leaf 2104), (3, leaf 2105), (7, leaf 2106)],
  branch [(0, leaf 2107), (1, leaf 2108)],
  branch [(0, leaf 2109), (1, leaf 2110)],
  branch [(0, leaf 2107), (1, leaf 2111)],
  branch [(0, leaf 2112), (1, leaf 2113)],
  branch [(0, leaf 2107), (1, leaf 2108)],
  branch [(0, leaf 2103), (1, leaf 2114)],
  branch [(0, leaf 2107), (1, leaf 2108)],
  branch [(0, leaf 2103), (1, leaf 2104), (3, leaf 2105), (7, leaf 2106)],
  branch [(0, leaf 2107), (1, leaf 2108)],
  branch [(0, leaf 2109), (1, leaf 2110)],
  branch [(0, leaf 2107), (1, leaf 2111)],
  branch [(0, leaf 2115), (1, leaf 2116)],
  branch [(0, leaf 2112), (1, leaf 2113)],
  branch [(0, leaf 2107), (1, leaf 2108)],
  branch [(0, leaf 2103), (1, leaf 2114)],
  branch [(0, leaf 2112), (1, leaf 2113)],
  branch [(0, leaf 2107), (1, leaf 2108)],
  branch [(0, leaf 2103), (1, leaf 2114)],
  branch [(0, leaf 2107), (1, leaf 2108)],
  branch [(0, leaf 2117), (1, leaf 2118)],
  branch [(0, leaf 2112), (1, leaf 2113)],
  branch [(0, leaf 2115), (1, leaf 2116)],
  branch [(0, leaf 2112), (1, leaf 2113)],
  branch [(0, leaf 2107), (1, leaf 2108)],
  branch [(0, leaf 2103), (1, leaf 2114)],
  branch [(0, leaf 2119), (1, leaf 2120)],
  branch [(0, leaf 2117), (1, leaf 2118)],
  branch [(0, leaf 2112), (1, leaf 2113)],
  branch [(0, leaf 2121), (128, leaf 2122), (129, leaf 2123), (131, leaf 2124), (135, leaf 2125), (143, leaf 2126), (159, leaf 2127), (191, leaf 2128), (255, leaf 2129)],
  branch [(0, leaf 2130), (1, leaf 2131), (3, leaf 2132), (7, leaf 2133), (15, leaf 2134), (31, leaf 2135), (63, leaf 2136), (127, leaf 2137), (255, branch [(0, leaf 1206), (1, leaf 1207)])],
  branch [(0, leaf 2137), (128, leaf 2064), (129, leaf 2138)],
  branch [(0, leaf 2139), (1, leaf 2140), (3, leaf 2141), (7, leaf 2142), (15, leaf 2143)],
  branch [(0, leaf 2139), (1, leaf 2140), (3, leaf 2141), (7, leaf 2142), (15, leaf 2143)],
  branch [(0, leaf 2144), (1, leaf 2145), (3, leaf 2146), (7, leaf 2147), (15, leaf 2148)],
  branch [(0, leaf 2149), (1, leaf 2150), (3, leaf 2151), (7, leaf 2152), (15, leaf 2153)],
  branch [(0, leaf 2078), (1, leaf 2154)],
  branch [(0, leaf 2155), (1, leaf 2156), (3, leaf 2157), (7, leaf 2158), (15, leaf 2159)],
  branch [(0, leaf 2062), (1, leaf 2160)],
  branch [(0, leaf 2161), (1, leaf 2162), (3, leaf 2163), (7, leaf 2164), (15, leaf 2159)],
  branch [(0, leaf 2064), (1, leaf 2138)],
  branch [(0, leaf 2139), (1, leaf 2140), (3, leaf 2141), (7, leaf 2142), (15, leaf 2143)],
  branch [(0, leaf 2139), (1, leaf 2140), (3, leaf 2141), (7, leaf 2142), (15, leaf 2143)],
  branch [(0, leaf 2165), (1, leaf 2166), (3, leaf 2167), (7, leaf 2168), (15, leaf 2169)],
  branch [(0, leaf 2085), (1, leaf 2170)],
  branch [(0, leaf 2078), (1, leaf 2154)],
  branch [(0, leaf 2171), (1, leaf 2172), (3, leaf 2173), (7, leaf 2174), (15, leaf 2159)],
  branch [(0, leaf 2155), (1, leaf 2156), (3, leaf 2157), (7, leaf 2158), (15, leaf 2159)],
  branch [(0, leaf 2062), (1, leaf 2160)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 896) (leaf 0))

private theorem checked896_900 (i : Nat) (hl : 896 ≤ i) (hh : i < 900) :
    checkRoot i = true :=
  checkBlock_sound (start := 896) (count := 4) rfl i hl hh
private theorem checked900_904 (i : Nat) (hl : 900 ≤ i) (hh : i < 904) :
    checkRoot i = true :=
  checkBlock_sound (start := 900) (count := 4) rfl i hl hh
private theorem checked896_904 (i : Nat) (hl : 896 ≤ i) (hh : i < 904) :
    checkRoot i = true :=
  replay_split checked896_900 checked900_904 i hl hh
private theorem checked904_908 (i : Nat) (hl : 904 ≤ i) (hh : i < 908) :
    checkRoot i = true :=
  checkBlock_sound (start := 904) (count := 4) rfl i hl hh
private theorem checked908_912 (i : Nat) (hl : 908 ≤ i) (hh : i < 912) :
    checkRoot i = true :=
  checkBlock_sound (start := 908) (count := 4) rfl i hl hh
private theorem checked904_912 (i : Nat) (hl : 904 ≤ i) (hh : i < 912) :
    checkRoot i = true :=
  replay_split checked904_908 checked908_912 i hl hh
private theorem checked896_912 (i : Nat) (hl : 896 ≤ i) (hh : i < 912) :
    checkRoot i = true :=
  replay_split checked896_904 checked904_912 i hl hh
private theorem checked912_916 (i : Nat) (hl : 912 ≤ i) (hh : i < 916) :
    checkRoot i = true :=
  checkBlock_sound (start := 912) (count := 4) rfl i hl hh
private theorem checked916_920 (i : Nat) (hl : 916 ≤ i) (hh : i < 920) :
    checkRoot i = true :=
  checkBlock_sound (start := 916) (count := 4) rfl i hl hh
private theorem checked912_920 (i : Nat) (hl : 912 ≤ i) (hh : i < 920) :
    checkRoot i = true :=
  replay_split checked912_916 checked916_920 i hl hh
private theorem checked920_924 (i : Nat) (hl : 920 ≤ i) (hh : i < 924) :
    checkRoot i = true :=
  checkBlock_sound (start := 920) (count := 4) rfl i hl hh
private theorem checked924_928 (i : Nat) (hl : 924 ≤ i) (hh : i < 928) :
    checkRoot i = true :=
  checkBlock_sound (start := 924) (count := 4) rfl i hl hh
private theorem checked920_928 (i : Nat) (hl : 920 ≤ i) (hh : i < 928) :
    checkRoot i = true :=
  replay_split checked920_924 checked924_928 i hl hh
private theorem checked912_928 (i : Nat) (hl : 912 ≤ i) (hh : i < 928) :
    checkRoot i = true :=
  replay_split checked912_920 checked920_928 i hl hh
private theorem checked896_928 (i : Nat) (hl : 896 ≤ i) (hh : i < 928) :
    checkRoot i = true :=
  replay_split checked896_912 checked912_928 i hl hh
private theorem checked928_932 (i : Nat) (hl : 928 ≤ i) (hh : i < 932) :
    checkRoot i = true :=
  checkBlock_sound (start := 928) (count := 4) rfl i hl hh
private theorem checked932_936 (i : Nat) (hl : 932 ≤ i) (hh : i < 936) :
    checkRoot i = true :=
  checkBlock_sound (start := 932) (count := 4) rfl i hl hh
private theorem checked928_936 (i : Nat) (hl : 928 ≤ i) (hh : i < 936) :
    checkRoot i = true :=
  replay_split checked928_932 checked932_936 i hl hh
private theorem checked936_940 (i : Nat) (hl : 936 ≤ i) (hh : i < 940) :
    checkRoot i = true :=
  checkBlock_sound (start := 936) (count := 4) rfl i hl hh
private theorem checked940_944 (i : Nat) (hl : 940 ≤ i) (hh : i < 944) :
    checkRoot i = true :=
  checkBlock_sound (start := 940) (count := 4) rfl i hl hh
private theorem checked936_944 (i : Nat) (hl : 936 ≤ i) (hh : i < 944) :
    checkRoot i = true :=
  replay_split checked936_940 checked940_944 i hl hh
private theorem checked928_944 (i : Nat) (hl : 928 ≤ i) (hh : i < 944) :
    checkRoot i = true :=
  replay_split checked928_936 checked936_944 i hl hh
private theorem checked944_948 (i : Nat) (hl : 944 ≤ i) (hh : i < 948) :
    checkRoot i = true :=
  checkBlock_sound (start := 944) (count := 4) rfl i hl hh
private theorem checked948_952 (i : Nat) (hl : 948 ≤ i) (hh : i < 952) :
    checkRoot i = true :=
  checkBlock_sound (start := 948) (count := 4) rfl i hl hh
private theorem checked944_952 (i : Nat) (hl : 944 ≤ i) (hh : i < 952) :
    checkRoot i = true :=
  replay_split checked944_948 checked948_952 i hl hh
private theorem checked952_956 (i : Nat) (hl : 952 ≤ i) (hh : i < 956) :
    checkRoot i = true :=
  checkBlock_sound (start := 952) (count := 4) rfl i hl hh
private theorem checked956_960 (i : Nat) (hl : 956 ≤ i) (hh : i < 960) :
    checkRoot i = true :=
  checkBlock_sound (start := 956) (count := 4) rfl i hl hh
private theorem checked952_960 (i : Nat) (hl : 952 ≤ i) (hh : i < 960) :
    checkRoot i = true :=
  replay_split checked952_956 checked956_960 i hl hh
private theorem checked944_960 (i : Nat) (hl : 944 ≤ i) (hh : i < 960) :
    checkRoot i = true :=
  replay_split checked944_952 checked952_960 i hl hh
private theorem checked928_960 (i : Nat) (hl : 928 ≤ i) (hh : i < 960) :
    checkRoot i = true :=
  replay_split checked928_944 checked944_960 i hl hh
private theorem checked896_960 (i : Nat) (hl : 896 ≤ i) (hh : i < 960) :
    checkRoot i = true :=
  replay_split checked896_928 checked928_960 i hl hh
private theorem checked960_964 (i : Nat) (hl : 960 ≤ i) (hh : i < 964) :
    checkRoot i = true :=
  checkBlock_sound (start := 960) (count := 4) rfl i hl hh
private theorem checked964_968 (i : Nat) (hl : 964 ≤ i) (hh : i < 968) :
    checkRoot i = true :=
  checkBlock_sound (start := 964) (count := 4) rfl i hl hh
private theorem checked960_968 (i : Nat) (hl : 960 ≤ i) (hh : i < 968) :
    checkRoot i = true :=
  replay_split checked960_964 checked964_968 i hl hh
private theorem checked968_972 (i : Nat) (hl : 968 ≤ i) (hh : i < 972) :
    checkRoot i = true :=
  checkBlock_sound (start := 968) (count := 4) rfl i hl hh
private theorem checked972_976 (i : Nat) (hl : 972 ≤ i) (hh : i < 976) :
    checkRoot i = true :=
  checkBlock_sound (start := 972) (count := 4) rfl i hl hh
private theorem checked968_976 (i : Nat) (hl : 968 ≤ i) (hh : i < 976) :
    checkRoot i = true :=
  replay_split checked968_972 checked972_976 i hl hh
private theorem checked960_976 (i : Nat) (hl : 960 ≤ i) (hh : i < 976) :
    checkRoot i = true :=
  replay_split checked960_968 checked968_976 i hl hh
private theorem checked976_980 (i : Nat) (hl : 976 ≤ i) (hh : i < 980) :
    checkRoot i = true :=
  checkBlock_sound (start := 976) (count := 4) rfl i hl hh
private theorem checked980_984 (i : Nat) (hl : 980 ≤ i) (hh : i < 984) :
    checkRoot i = true :=
  checkBlock_sound (start := 980) (count := 4) rfl i hl hh
private theorem checked976_984 (i : Nat) (hl : 976 ≤ i) (hh : i < 984) :
    checkRoot i = true :=
  replay_split checked976_980 checked980_984 i hl hh
private theorem checked984_988 (i : Nat) (hl : 984 ≤ i) (hh : i < 988) :
    checkRoot i = true :=
  checkBlock_sound (start := 984) (count := 4) rfl i hl hh
private theorem checked988_992 (i : Nat) (hl : 988 ≤ i) (hh : i < 992) :
    checkRoot i = true :=
  checkBlock_sound (start := 988) (count := 4) rfl i hl hh
private theorem checked984_992 (i : Nat) (hl : 984 ≤ i) (hh : i < 992) :
    checkRoot i = true :=
  replay_split checked984_988 checked988_992 i hl hh
private theorem checked976_992 (i : Nat) (hl : 976 ≤ i) (hh : i < 992) :
    checkRoot i = true :=
  replay_split checked976_984 checked984_992 i hl hh
private theorem checked960_992 (i : Nat) (hl : 960 ≤ i) (hh : i < 992) :
    checkRoot i = true :=
  replay_split checked960_976 checked976_992 i hl hh
private theorem checked992_996 (i : Nat) (hl : 992 ≤ i) (hh : i < 996) :
    checkRoot i = true :=
  checkBlock_sound (start := 992) (count := 4) rfl i hl hh
private theorem checked996_1000 (i : Nat) (hl : 996 ≤ i) (hh : i < 1000) :
    checkRoot i = true :=
  checkBlock_sound (start := 996) (count := 4) rfl i hl hh
private theorem checked992_1000 (i : Nat) (hl : 992 ≤ i) (hh : i < 1000) :
    checkRoot i = true :=
  replay_split checked992_996 checked996_1000 i hl hh
private theorem checked1000_1004 (i : Nat) (hl : 1000 ≤ i) (hh : i < 1004) :
    checkRoot i = true :=
  checkBlock_sound (start := 1000) (count := 4) rfl i hl hh
private theorem checked1004_1008 (i : Nat) (hl : 1004 ≤ i) (hh : i < 1008) :
    checkRoot i = true :=
  checkBlock_sound (start := 1004) (count := 4) rfl i hl hh
private theorem checked1000_1008 (i : Nat) (hl : 1000 ≤ i) (hh : i < 1008) :
    checkRoot i = true :=
  replay_split checked1000_1004 checked1004_1008 i hl hh
private theorem checked992_1008 (i : Nat) (hl : 992 ≤ i) (hh : i < 1008) :
    checkRoot i = true :=
  replay_split checked992_1000 checked1000_1008 i hl hh
private theorem checked1008_1012 (i : Nat) (hl : 1008 ≤ i) (hh : i < 1012) :
    checkRoot i = true :=
  checkBlock_sound (start := 1008) (count := 4) rfl i hl hh
private theorem checked1012_1016 (i : Nat) (hl : 1012 ≤ i) (hh : i < 1016) :
    checkRoot i = true :=
  checkBlock_sound (start := 1012) (count := 4) rfl i hl hh
private theorem checked1008_1016 (i : Nat) (hl : 1008 ≤ i) (hh : i < 1016) :
    checkRoot i = true :=
  replay_split checked1008_1012 checked1012_1016 i hl hh
private theorem checked1016_1020 (i : Nat) (hl : 1016 ≤ i) (hh : i < 1020) :
    checkRoot i = true :=
  checkBlock_sound (start := 1016) (count := 4) rfl i hl hh
private theorem checked1020_1024 (i : Nat) (hl : 1020 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  checkBlock_sound (start := 1020) (count := 4) rfl i hl hh
private theorem checked1016_1024 (i : Nat) (hl : 1016 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  replay_split checked1016_1020 checked1020_1024 i hl hh
private theorem checked1008_1024 (i : Nat) (hl : 1008 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  replay_split checked1008_1016 checked1016_1024 i hl hh
private theorem checked992_1024 (i : Nat) (hl : 992 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  replay_split checked992_1008 checked1008_1024 i hl hh
private theorem checked960_1024 (i : Nat) (hl : 960 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  replay_split checked960_992 checked992_1024 i hl hh
private theorem checked896_1024 (i : Nat) (hl : 896 ≤ i) (hh : i < 1024) :
    checkRoot i = true :=
  replay_split checked896_960 checked960_1024 i hl hh

theorem covered (i : Nat) (hl : 896 ≤ i)
    (hh : i < 1024) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked896_1024 i hl hh)

set_option linter.style.longLine.maxLineLength 329

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target55.Roots0896
