/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0896
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target54/RootChecks/Block0/Roots0896.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Data

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0896

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 1950), (1, leaf 1951)],
  branch [(0, leaf 1992), (32, leaf 1993), (64, leaf 1994), (96, leaf 1995), (224, branch [(0, leaf 1100), (1, leaf 1101)]), (225, branch [(0, leaf 1102), (1, leaf 1103)]), (226, branch [(0, leaf 1104), (1, leaf 1105)]), (227, branch [(0, leaf 1106), (1, leaf 1103)]), (228, branch [(0, leaf 1107), (1, leaf 1108)]), (229, branch
    [(0, leaf 1102), (1, leaf 1103)]), (230, branch [(0, leaf 1109), (1, leaf 1105)]), (231, branch [(0, leaf 1110), (1, leaf 1103)]), (232, branch [(0, leaf 1111), (1, leaf 1112)]), (233, branch [(0, leaf 1102), (1, leaf 1103)]), (234, branch [(0, leaf 1104), (1, leaf 1105)]), (235, branch [(0, leaf 1106), (1, leaf 1103)]),
    (236, branch [(0, leaf 1107), (1, leaf 1108)]), (237, branch [(0, leaf 1102), (1, leaf 1103)]), (238, branch [(0, leaf 1113), (2, leaf 1114)]), (239, branch [(0, leaf 1115), (32, leaf 1116)]), (240, leaf 1932)],
  branch [(0, leaf 1933), (1, leaf 1934)],
  branch [(0, leaf 1958), (128, branch [(0, leaf 1117), (1, leaf 1095)]), (129, leaf 1959), (130, leaf 1996), (131, leaf 1997), (132, leaf 1998), (136, leaf 1999), (144, leaf 1964), (160, branch [(0, leaf 1117), (1, leaf 1095)]), (192, branch [(0, leaf 1117), (1, leaf 1095)]), (224, branch [(0, leaf 1117), (1, leaf 1095)])],
  branch [(0, leaf 1975), (1, leaf 1968)],
  branch [(0, leaf 2000), (1, leaf 2001)],
  branch [(0, leaf 2002), (128, branch [(0, leaf 1118), (1, leaf 1097)]), (129, leaf 1968), (130, leaf 1977), (132, leaf 1978), (136, leaf 1979), (144, leaf 1980), (160, branch [(0, leaf 1118), (1, leaf 1097)]), (192, branch [(0, leaf 1118), (1, leaf 1097)]), (224, branch [(0, leaf 1118), (1, leaf 1097)])],
  branch [(0, leaf 2003), (1, leaf 1982), (64, branch [(0, leaf 1119), (1, leaf 1099)]), (66, leaf 1989), (68, leaf 1990), (72, leaf 1979), (80, leaf 1991), (96, branch [(0, leaf 1119), (1, leaf 1099)]), (128, branch [(0, leaf 1120), (1, leaf 1099)]), (160, branch [(0, leaf 1120), (1, leaf 1099)]), (192, branch [(0, leaf 1121),
    (64, leaf 1122), (192, branch [(0, leaf 276), (1, leaf 277)]), (193, leaf 1099), (194, leaf 1123), (196, leaf 1124), (200, leaf 1125), (208, leaf 1126), (224, branch [(0, leaf 276), (1, leaf 277)]), (448, leaf 1127)]), (224, branch [(0, leaf 1121), (64, leaf 1122), (192, branch [(0, leaf 276), (1, leaf 277)]), (193, leaf
    1099), (194, leaf 1123), (196, leaf 1124), (200, leaf 1125), (208, leaf 1126), (224, branch [(0, leaf 276), (1, leaf 277)]), (448, leaf 1127)])],
  branch [(0, leaf 2004), (32, leaf 2005), (96, leaf 2006), (224, branch [(0, leaf 1128), (1, leaf 1129)]), (225, leaf 2007), (226, leaf 2008), (228, leaf 2009), (232, leaf 2010), (240, leaf 2011)],
  branch [(0, leaf 2004), (32, leaf 2012), (33, leaf 2007), (96, leaf 2006), (224, branch [(0, leaf 1128), (1, leaf 1129)]), (226, leaf 2008), (228, leaf 2009), (232, leaf 2010), (240, leaf 2011)],
  branch [(0, leaf 2013), (1, leaf 2007)],
  branch [(0, leaf 2006), (128, branch [(0, leaf 1128), (1, leaf 1129)]), (129, leaf 2007), (130, leaf 2008), (132, leaf 2009), (136, leaf 2010), (144, leaf 2011), (160, branch [(0, leaf 1128), (1, leaf 1129)]), (192, branch [(0, leaf 1128), (1, leaf 1129)]), (224, branch [(0, leaf 1128), (1, leaf 1129)])],
  branch [(0, branch [(0, leaf 1130), (1, leaf 1131)]), (1, leaf 2014), (2, leaf 2015), (4, leaf 2016), (8, leaf 2017), (16, leaf 2018), (32, branch [(0, leaf 1132), (1, leaf 1131)]), (64, branch [(0, leaf 1133), (1, leaf 1131)]), (96, branch [(0, leaf 1134), (32, leaf 1135), (96, branch [(0, leaf 278), (1, leaf 279)]), (97,
    leaf 1131), (98, leaf 1136), (100, leaf 1137), (104, leaf 1138), (112, leaf 1139), (224, branch [(0, leaf 278), (1, leaf 279)]), (352, leaf 1140)]), (128, branch [(0, leaf 1130), (1, leaf 1131)]), (160, branch [(0, leaf 1141), (32, leaf 1142), (160, branch [(0, leaf 280), (1, leaf 279)]), (161, leaf 1131), (162, leaf 1136),
    (164, leaf 1137), (168, leaf 1138), (176, leaf 1139), (224, branch [(0, leaf 280), (1, leaf 279)]), (416, leaf 1140)]), (192, branch [(0, leaf 1143), (64, leaf 1144), (192, branch [(0, leaf 281), (1, leaf 279)]), (193, leaf 1131), (194, leaf 1136), (196, leaf 1137), (200, leaf 1138), (208, leaf 1139), (224, branch [(0, leaf
    281), (1, leaf 279)]), (448, leaf 1140)]), (224, branch [(0, leaf 1145), (1, leaf 1131), (32, leaf 1146), (64, leaf 1147), (96, branch [(0, leaf 282), (1, leaf 279)]), (98, leaf 1136), (100, leaf 1137), (104, leaf 1138), (112, leaf 1139), (160, branch [(0, leaf 283), (1, leaf 279)]), (192, branch [(0, leaf 284), (1, leaf
    279)]), (224, branch [(0, leaf 285), (32, leaf 286), (96, leaf 287), (224, branch [(0, leaf 15), (1, leaf 16)]), (225, leaf 279), (226, leaf 288), (228, leaf 289), (232, leaf 290), (240, leaf 291), (480, leaf 292), (736, leaf 293)]), (352, leaf 1140)])],
  branch [(0, leaf 2019), (1, leaf 2020), (3, leaf 2021), (7, leaf 2022), (15, leaf 2023), (31, leaf 2024)],
  branch [(0, leaf 2025), (1, leaf 2026), (3, leaf 2027), (7, leaf 2028), (15, leaf 2029)],
  branch [(0, leaf 2030), (1, leaf 2031)],
  branch [(0, leaf 2030), (1, leaf 2032), (3, leaf 2033), (7, leaf 2034), (15, leaf 2035)],
  branch [(0, leaf 2036), (1, leaf 2037), (3, leaf 2038), (7, leaf 2039), (15, leaf 2040)],
  branch [(0, leaf 2041), (1, leaf 2042)],
  branch [(0, leaf 2025), (1, leaf 2026), (3, leaf 2027), (7, leaf 2028), (15, leaf 2043)],
  branch [(0, leaf 2030), (1, leaf 2031)],
  branch [(0, leaf 2044), (1, leaf 2045)],
  branch [(0, leaf 2046), (1, leaf 2047), (3, leaf 2048), (7, leaf 2049), (15, leaf 2050)],
  branch [(0, leaf 2051), (1, leaf 2042)],
  branch [(0, leaf 2025), (1, leaf 2026), (3, leaf 2027), (7, leaf 2028), (15, leaf 2043)],
  branch [(0, leaf 2052), (1, leaf 2053)],
  branch [(0, leaf 2054), (1, leaf 2055), (3, leaf 2056), (7, leaf 2057), (15, leaf 2050)],
  branch [(0, leaf 2051), (1, leaf 2042)],
  branch [(0, leaf 2058), (1, leaf 2059)],
  branch [(0, leaf 2060), (1, leaf 2061), (2, leaf 2062), (3, leaf 2063), (7, leaf 2064), (15, leaf 2050)],
  branch [(0, leaf 2065), (128, leaf 2066), (129, leaf 2067), (131, leaf 2068), (135, leaf 2069), (143, leaf 2070), (159, leaf 2071), (191, leaf 2072), (255, leaf 2073)],
  branch [(0, leaf 2074), (1, leaf 2075), (3, leaf 2076), (7, leaf 2077), (15, leaf 2078)],
  branch [(0, leaf 2079), (1, leaf 2080)],
  branch [(0, leaf 2081), (1, leaf 2082), (3, leaf 2083), (7, leaf 2084), (15, leaf 2078)],
  branch [(0, leaf 2079), (1, leaf 2085), (3, leaf 2086), (7, leaf 2087), (15, leaf 2088)],
  branch [(0, leaf 2089), (1, leaf 2090), (3, leaf 2091), (7, leaf 2092), (15, leaf 2093)],
  branch [(0, leaf 2094), (1, leaf 2095)],
  branch [(0, leaf 2096), (1, leaf 2097)],
  branch [(0, leaf 2098), (1, leaf 2080)],
  branch [(0, leaf 2099), (1, leaf 2100), (3, leaf 2101), (7, leaf 2102), (15, leaf 2103)],
  branch [(0, leaf 2104), (1, leaf 2105), (3, leaf 2106), (7, leaf 2107), (15, leaf 2108)],
  branch [(0, leaf 2109), (1, leaf 2110), (3, leaf 2111), (7, leaf 2112), (15, leaf 2113)],
  branch [(0, leaf 2114), (1, leaf 2080)],
  branch [(0, leaf 2099), (1, leaf 2100), (3, leaf 2101), (7, leaf 2102), (15, leaf 2103)],
  branch [(0, leaf 2074), (1, leaf 2075), (3, leaf 2076), (7, leaf 2077), (15, leaf 2115)],
  branch [(0, leaf 2079), (1, leaf 2080)],
  branch [(0, leaf 2099), (1, leaf 2100), (3, leaf 2101), (7, leaf 2102), (15, leaf 2103)],
  branch [(0, leaf 2104), (1, leaf 2105), (3, leaf 2106), (7, leaf 2107), (15, leaf 2108)],
  branch [(0, leaf 2116), (1, leaf 2097)],
  branch [(0, leaf 2117), (1, leaf 2118)],
  branch [(0, leaf 2119), (1, leaf 2120), (3, leaf 2121), (7, leaf 2122), (15, leaf 2093)],
  branch [(0, leaf 2123), (1, leaf 2095)],
  branch [(0, leaf 2124), (1, leaf 2097)],
  branch [(0, leaf 2125), (1, leaf 2080)],
  branch [(0, leaf 2089), (1, leaf 2090), (3, leaf 2091), (7, leaf 2092), (15, leaf 2093)],
  branch [(0, leaf 2094), (1, leaf 2095)],
  branch [(0, leaf 2098), (1, leaf 2080)],
  branch [(0, leaf 2099), (1, leaf 2100), (3, leaf 2101), (7, leaf 2102), (15, leaf 2103)],
  branch [(0, leaf 2109), (1, leaf 2110), (3, leaf 2111), (7, leaf 2112), (15, leaf 2113)],
  branch [(0, leaf 2089), (1, leaf 2090), (3, leaf 2091), (7, leaf 2092), (15, leaf 2093)],
  branch [(0, leaf 2094), (1, leaf 2095)],
  branch [(0, leaf 2096), (1, leaf 2097)],
  branch [(0, leaf 2104), (1, leaf 2105), (3, leaf 2106), (7, leaf 2107), (15, leaf 2108)],
  branch [(0, leaf 2099), (1, leaf 2100), (3, leaf 2101), (7, leaf 2102), (15, leaf 2103)],
  branch [(0, leaf 2126), (1, leaf 2127)],
  branch [(0, leaf 2128), (1, leaf 2118)],
  branch [(0, leaf 2129), (1, leaf 2130), (3, leaf 2131), (7, leaf 2132), (15, leaf 2093)],
  branch [(0, leaf 2123), (1, leaf 2095)],
  branch [(0, leaf 2125), (1, leaf 2080)],
  branch [(0, leaf 2117), (1, leaf 2118)],
  branch [(0, leaf 2119), (1, leaf 2120), (3, leaf 2121), (7, leaf 2122), (15, leaf 2093)],
  branch [(0, leaf 2124), (1, leaf 2097)],
  branch [(0, leaf 2089), (1, leaf 2090), (3, leaf 2091), (7, leaf 2092), (15, leaf 2093)],
  branch [(0, leaf 2094), (1, leaf 2095)],
  branch [(0, leaf 2133), (1, leaf 2134)],
  branch [(0, leaf 2126), (1, leaf 2127)],
  branch [(0, leaf 2128), (1, leaf 2118)],
  branch [(0, leaf 2135), (1, leaf 2136), (2, leaf 2137), (3, leaf 2138), (7, leaf 2139), (15, leaf 2093)],
  branch [(0, leaf 2140), (128, leaf 2141), (129, leaf 2142), (131, leaf 2143), (135, leaf 2144), (143, leaf 2145), (159, leaf 2146), (191, leaf 2147), (255, leaf 2148)],
  branch [(0, leaf 2149), (1, leaf 2150), (3, leaf 2151), (7, leaf 2152)],
  branch [(0, leaf 2153), (1, leaf 2154)],
  branch [(0, leaf 2155), (1, leaf 2156), (3, leaf 2157), (7, leaf 2158)],
  branch [(0, leaf 2159), (1, leaf 2160), (3, leaf 2161), (7, leaf 2162)],
  branch [(0, leaf 2163), (1, leaf 2164)],
  branch [(0, leaf 2165), (1, leaf 2154)],
  branch [(0, leaf 2166), (1, leaf 2167), (3, leaf 2168), (7, leaf 2169)],
  branch [(0, leaf 2170), (1, leaf 2154)],
  branch [(0, leaf 2149), (1, leaf 2150), (3, leaf 2151), (7, leaf 2171)],
  branch [(0, leaf 2153), (1, leaf 2154)],
  branch [(0, leaf 2155), (1, leaf 2156), (3, leaf 2157), (7, leaf 2158)],
  branch [(0, leaf 2159), (1, leaf 2172)],
  branch [(0, leaf 2173), (1, leaf 2174)],
  branch [(0, leaf 2175), (1, leaf 2164)],
  branch [(0, leaf 2176), (1, leaf 2154)],
  branch [(0, leaf 2166), (1, leaf 2167), (3, leaf 2168), (7, leaf 2169)],
  branch [(0, leaf 2163), (1, leaf 2164)],
  branch [(0, leaf 2165), (1, leaf 2154)],
  branch [(0, leaf 2166), (1, leaf 2177)],
  branch [(0, leaf 2170), (1, leaf 2154)],
  branch [(0, leaf 2178), (1, leaf 2179)],
  branch [(0, leaf 2175), (1, leaf 2164)],
  branch [(0, leaf 2173), (1, leaf 2174)],
  branch [(0, leaf 2175), (1, leaf 2164)],
  branch [(0, leaf 2176), (1, leaf 2154)],
  branch [(0, leaf 2166), (1, leaf 2177)],
  branch [(0, leaf 2180), (1, leaf 2181)],
  branch [(0, leaf 2178), (1, leaf 2179)],
  branch [(0, leaf 2175), (1, leaf 2164)],
  branch [(0, leaf 2182), (128, leaf 2183), (129, leaf 2184), (131, leaf 2185)],
  branch [(0, leaf 2186), (1, leaf 2187), (3, leaf 2188), (7, leaf 2189), (15, leaf 2190), (31, leaf 2191), (63, leaf 2192), (127, leaf 2193), (255, branch [(0, leaf 1148), (1, leaf 1149)])],
  branch [(0, leaf 2194), (1, leaf 2195)],
  branch [(0, leaf 2196), (1, leaf 2197), (3, leaf 2198), (7, leaf 2199), (15, leaf 2200)],
  branch [(0, leaf 2196), (1, leaf 2197), (3, leaf 2198), (7, leaf 2199), (15, leaf 2200)],
  branch [(0, leaf 2201), (1, leaf 2202), (3, leaf 2203), (7, leaf 2204), (15, leaf 2078)],
  branch [(0, leaf 2205), (1, leaf 2206), (3, leaf 2207), (7, leaf 2208), (15, leaf 2209)],
  branch [(0, leaf 2210), (1, leaf 2211)],
  branch [(0, leaf 2212), (1, leaf 2213), (3, leaf 2214), (7, leaf 2215), (15, leaf 2216)],
  branch [(0, leaf 2217), (1, leaf 2218)],
  branch [(0, leaf 2219), (1, leaf 2220), (3, leaf 2221), (7, leaf 2222), (15, leaf 2216)],
  branch [(0, leaf 2194), (1, leaf 2195)],
  branch [(0, leaf 2196), (1, leaf 2197), (3, leaf 2198), (7, leaf 2199), (15, leaf 2200)],
  branch [(0, leaf 2196), (1, leaf 2197), (3, leaf 2198), (7, leaf 2199), (15, leaf 2200)],
  branch [(0, leaf 2223), (1, leaf 2224), (3, leaf 2225), (7, leaf 2226), (15, leaf 2227)],
  branch [(0, leaf 2228), (1, leaf 2229)],
  branch [(0, leaf 2210), (1, leaf 2211)],
  branch [(0, leaf 2230), (1, leaf 2231), (3, leaf 2232), (7, leaf 2132), (15, leaf 2216)],
  branch [(0, leaf 2212), (1, leaf 2213), (3, leaf 2214), (7, leaf 2215), (15, leaf 2216)],
  branch [(0, leaf 2217), (1, leaf 2218)]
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

theorem covered (patterns : PatternsChecked edges table) (i : Nat) (hl : 896 ≤ i)
    (hh : i < 1024) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns (YoshidaTen.catalog_bound i) (checked896_1024 i hl hh)

set_option linter.style.longLine.maxLineLength 329

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target54.Roots0896
