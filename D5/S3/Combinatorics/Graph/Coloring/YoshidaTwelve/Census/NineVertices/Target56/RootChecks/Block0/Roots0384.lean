/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0384
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0384.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0384

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2025), (1, leaf 2026), (3, leaf 2027), (7, leaf 2028), (15, leaf 2016)],
  branch [(0, leaf 2081), (1, leaf 2082), (3, leaf 2083), (7, leaf 2084), (15, leaf 2085)],
  branch [(0, leaf 2086), (1, leaf 2087), (3, leaf 2088), (7, leaf 2089), (15, leaf 2090), (31, leaf
    2046)],
  branch [(0, leaf 2091), (1, leaf 2092), (3, leaf 2093), (7, leaf 2094), (15, leaf 2051)],
  branch [(0, leaf 2095), (1, leaf 2096), (3, leaf 2097), (7, leaf 2098), (15, leaf 2072)],
  branch [(0, leaf 2099), (1, leaf 2100), (3, leaf 2101), (7, leaf 2102), (15, leaf 2016)],
  branch [(0, leaf 1998), (1, leaf 1999), (3, leaf 2000), (7, leaf 2103), (15, leaf 2104), (31, leaf
    2105), (63, leaf 2106), (127, leaf 2005), (255, branch [(0, leaf 2199), (1, leaf 2200)])],
  branch [(0, leaf 2060), (1, leaf 2061), (3, leaf 2062), (7, leaf 2063), (15, leaf 2064), (31, leaf
    2065)],
  branch [(0, leaf 2006), (1, leaf 2007), (3, leaf 2008), (7, leaf 2009), (15, leaf 2010), (31, leaf
    2011)],
  branch [(0, leaf 2030), (1, leaf 2031), (3, leaf 2032), (7, leaf 2033), (15, leaf 2072)],
  branch [(0, leaf 2012), (1, leaf 2013), (3, leaf 2014), (7, leaf 2015), (15, leaf 2016)],
  branch [(0, leaf 2107), (1, leaf 2108), (2, leaf 2109), (3, leaf 2110), (7, leaf 2111), (15, leaf
    2112)],
  branch [(0, leaf 2113), (1, leaf 2114), (2, leaf 2115), (3, leaf 2116), (7, leaf 2117), (15, leaf 2118),
    (47, leaf 2119), (111, leaf 2120), (239, branch [(0, leaf 2208), (1, leaf 2209)]), (255, leaf 2046)],
  branch [(0, leaf 2121), (1, leaf 2122), (2, leaf 2123), (3, leaf 2124), (11, leaf 2051)],
  branch [(0, leaf 2125), (1, leaf 2126), (2, leaf 2127), (3, leaf 2128), (6, leaf 2129), (7, leaf 2130),
    (14, leaf 2016)],
  branch [(0, leaf 2131), (1, leaf 2132), (128, branch [(0, leaf 2210), (1, leaf 2211), (3, leaf 2212),
    (7, leaf 2213), (15, leaf 2214)]), (129, branch [(0, leaf 2215), (1, leaf 2216)]), (130, branch [(0,
    leaf 2217), (1, leaf 2218)]), (131, branch [(0, leaf 2219), (1, leaf 2220)]), (132, branch [(0, leaf
    2210), (1, leaf 2221)]), (133, branch [(0, leaf 2215), (1, leaf 2222)]), (134, branch [(0, leaf 2223),
    (1, leaf 2218)]), (135, branch [(0, leaf 2224), (1, leaf 2225)]), (136, leaf 2133), (137, leaf 2134),
    (139, leaf 2135), (143, leaf 2136), (144, leaf 2137), (145, leaf 2138), (147, leaf 2139), (151, leaf
    2140), (159, leaf 2141), (160, branch [(0, leaf 2210), (1, leaf 2226)]), (161, branch [(0, leaf 2215),
    (1, leaf 2227)]), (162, branch [(0, leaf 2217), (1, leaf 2218)]), (163, branch [(0, leaf 2219), (1,
    leaf 2220)]), (164, branch [(0, leaf 2210), (1, leaf 2221)]), (165, branch [(0, leaf 2215), (1, leaf
    2222)]), (166, branch [(0, leaf 2223), (1, leaf 2218)]), (167, branch [(0, leaf 2224), (1, leaf
    2225)]), (191, leaf 2142), (192, branch [(0, leaf 2210), (1, leaf 2228)]), (193, branch [(0, leaf
    2215), (1, leaf 2229)]), (194, branch [(0, leaf 2217), (1, leaf 2218)]), (195, branch [(0, leaf 2219),
    (1, leaf 2220)]), (196, branch [(0, leaf 2210), (1, leaf 2221)]), (197, branch [(0, leaf 2215), (1,
    leaf 2222)]), (198, branch [(0, leaf 2223), (1, leaf 2218)]), (199, branch [(0, leaf 2224), (1, leaf
    2225)]), (224, branch [(0, leaf 2210), (1, leaf 2226)]), (225, branch [(0, leaf 2215), (1, leaf
    2227)]), (226, branch [(0, leaf 2217), (1, leaf 2218)]), (227, branch [(0, leaf 2219), (1, leaf
    2220)]), (228, branch [(0, leaf 2210), (1, leaf 2221)]), (229, branch [(0, leaf 2215), (1, leaf
    2222)]), (230, branch [(0, leaf 2223), (1, leaf 2218)]), (231, branch [(0, leaf 2224), (1, leaf
    2225)]), (255, leaf 2143)],
  branch [(0, leaf 2144), (1, leaf 2145), (3, leaf 2146), (7, leaf 2147), (15, leaf 2148), (31, leaf
    2149)],
  branch [(0, leaf 2150), (1, leaf 2151), (3, leaf 2152), (7, leaf 2153), (15, leaf 2154), (31, leaf
    2155)],
  branch [(0, leaf 2144), (1, leaf 2145), (3, leaf 2146), (7, leaf 2156)],
  branch [(0, leaf 2157), (1, leaf 2158)],
  branch [(0, leaf 2144), (1, leaf 2145), (3, leaf 2146), (7, leaf 2147), (15, leaf 2148), (31, leaf
    2149)],
  branch [(0, leaf 2157), (1, leaf 2159), (3, leaf 2160), (7, leaf 2161), (15, leaf 2162), (31, leaf
    2163)],
  branch [(0, leaf 2164), (1, leaf 2165), (3, leaf 2166), (7, leaf 2167), (15, leaf 2168), (31, leaf
    2169)],
  branch [(0, leaf 2170), (1, leaf 2171), (3, leaf 2172), (7, leaf 2173)],
  branch [(0, leaf 2164), (1, leaf 2174)],
  branch [(0, leaf 2170), (1, leaf 2171), (3, leaf 2172), (7, leaf 2175), (15, leaf 2176), (31, leaf
    2177)],
  branch [(0, leaf 2164), (1, leaf 2165), (3, leaf 2166), (7, leaf 2178)],
  branch [(0, leaf 2179), (1, leaf 2180), (3, leaf 2181), (7, leaf 2182), (15, leaf 2183), (31, leaf
    2184)],
  branch [(0, leaf 2185), (1, leaf 2186)],
  branch [(0, leaf 2150), (1, leaf 2151), (3, leaf 2152), (7, leaf 2153), (15, leaf 2154), (31, leaf
    2155)],
  branch [(0, leaf 2187), (1, leaf 2188), (3, leaf 2189), (7, leaf 2190), (15, leaf 2191), (31, leaf
    2163)],
  branch [(0, leaf 2144), (1, leaf 2145), (3, leaf 2146), (7, leaf 2156)],
  branch [(0, leaf 2157), (1, leaf 2158)],
  branch [(0, leaf 2164), (1, leaf 2174)],
  branch [(0, leaf 2144), (1, leaf 2145), (3, leaf 2146), (7, leaf 2147), (15, leaf 2148), (31, leaf
    2149)],
  branch [(0, leaf 2157), (1, leaf 2159), (3, leaf 2160), (7, leaf 2161), (15, leaf 2162), (31, leaf
    2163)],
  branch [(0, leaf 2170), (1, leaf 2171), (3, leaf 2172), (7, leaf 2173)],
  branch [(0, leaf 2192), (1, leaf 2193)],
  branch [(0, leaf 2194), (1, leaf 2195), (3, leaf 2196), (7, leaf 2197), (15, leaf 2198), (31, leaf
    2184)],
  branch [(0, leaf 2199), (1, leaf 2186)],
  branch [(0, leaf 2200), (1, leaf 2158)],
  branch [(0, leaf 2150), (1, leaf 2151), (3, leaf 2152), (7, leaf 2153), (15, leaf 2154), (31, leaf
    2155)],
  branch [(0, leaf 2144), (1, leaf 2145), (3, leaf 2146), (7, leaf 2156)],
  branch [(0, leaf 2157), (1, leaf 2158)],
  branch [(0, leaf 2201), (1, leaf 2202), (2, leaf 2203)],
  branch [(0, leaf 2204), (1, leaf 2205), (2, leaf 2206), (3, leaf 2207), (7, leaf 2208), (15, leaf 2209),
    (47, leaf 2210), (111, leaf 2211), (239, branch [(0, leaf 2230), (1, leaf 2231)]), (255, leaf 2184)],
  branch [(0, leaf 2212), (1, leaf 2186), (2, leaf 2213)],
  branch [(0, leaf 2214), (1, leaf 2215), (3, leaf 2216), (7, leaf 2217), (15, leaf 2218), (31, leaf
    2219), (63, leaf 2220), (127, leaf 2221), (128, branch [(0, leaf 2232), (1, leaf 2233)]), (130, leaf
    2222), (132, leaf 2223), (136, leaf 2224), (144, leaf 2225), (160, branch [(0, leaf 2232), (1, leaf
    2233)]), (192, branch [(0, leaf 2232), (1, leaf 2233)]), (224, branch [(0, leaf 2232), (1, leaf
    2233)]), (255, leaf 2226)],
  branch [(0, leaf 2227), (1, leaf 2228), (3, leaf 2229), (7, leaf 2230), (15, leaf 2231), (31, leaf
    2232), (63, leaf 2233), (127, leaf 2234), (255, branch [(0, leaf 2234), (1, leaf 2235)])],
  branch [(0, leaf 2235), (1, leaf 2236), (3, leaf 2237), (7, leaf 2238), (15, leaf 2239), (31, leaf
    2240)],
  branch [(0, leaf 2241), (1, leaf 2242), (3, leaf 2243), (7, leaf 2244), (15, leaf 2245), (31, leaf
    2246), (63, leaf 2247), (127, leaf 2248), (255, branch [(0, leaf 2236), (1, leaf 2237)])],
  branch [(0, leaf 2249), (1, leaf 2250), (3, leaf 2251), (7, leaf 2252), (15, leaf 2253), (31, leaf
    2254)],
  branch [(0, leaf 2249), (1, leaf 2250), (3, leaf 2251), (7, leaf 2252), (15, leaf 2255)],
  branch [(0, leaf 2256), (1, leaf 2257), (3, leaf 2258), (7, leaf 2259), (15, leaf 2260), (31, leaf
    2261)],
  branch [(0, leaf 2262), (1, leaf 2263), (3, leaf 2264), (7, leaf 2265), (15, leaf 2266)],
  branch [(0, leaf 2267), (1, leaf 2268), (3, leaf 2269), (7, leaf 2270), (15, leaf 2271)],
  branch [(0, leaf 2272), (1, leaf 2273), (3, leaf 2274), (7, leaf 2275), (15, leaf 2276), (31, leaf
    2232), (63, leaf 2277), (127, leaf 2278), (255, branch [(0, leaf 2238), (1, leaf 2235)])],
  branch [(0, leaf 2235), (1, leaf 2236), (3, leaf 2237), (7, leaf 2238), (15, leaf 2239), (31, leaf
    2240)],
  branch [(0, leaf 2279), (1, leaf 2280), (3, leaf 2281), (7, leaf 2282), (15, leaf 2283), (31, leaf
    2284)],
  branch [(0, leaf 2285), (1, leaf 2286), (3, leaf 2287), (7, leaf 2288), (15, leaf 2271)],
  branch [(0, leaf 2249), (1, leaf 2250), (3, leaf 2251), (7, leaf 2252), (15, leaf 2255)],
  branch [(0, leaf 2227), (1, leaf 2228), (3, leaf 2229), (7, leaf 2230), (15, leaf 2231), (31, leaf
    2232), (63, leaf 2233), (127, leaf 2234), (255, branch [(0, leaf 2234), (1, leaf 2235)])],
  branch [(0, leaf 2235), (1, leaf 2236), (3, leaf 2237), (7, leaf 2238), (15, leaf 2239), (31, leaf
    2240)],
  branch [(0, leaf 2289), (1, leaf 2082), (3, leaf 2290), (7, leaf 2291), (15, leaf 2292)],
  branch [(0, leaf 2293), (1, leaf 2087), (3, leaf 2294), (7, leaf 2259), (15, leaf 2295), (31, leaf
    2261)],
  branch [(0, leaf 2296), (1, leaf 2297), (3, leaf 2298), (7, leaf 2299), (15, leaf 2266)],
  branch [(0, leaf 2300), (1, leaf 2096), (3, leaf 2301), (7, leaf 2302), (15, leaf 2271)],
  branch [(0, leaf 2256), (1, leaf 2257), (3, leaf 2258), (7, leaf 2303), (15, leaf 2260), (31, leaf
    2261)],
  branch [(0, leaf 2262), (1, leaf 2263), (3, leaf 2264), (7, leaf 2265), (15, leaf 2266)],
  branch [(0, leaf 2267), (1, leaf 2268), (3, leaf 2269), (7, leaf 2270), (15, leaf 2271)],
  branch [(0, leaf 2304), (1, leaf 2305), (2, leaf 2306), (3, leaf 2307), (7, leaf 2308), (15, leaf 2309),
    (31, leaf 2232), (63, leaf 2310), (127, leaf 2311), (255, branch [(0, leaf 2239), (1, leaf 2235)])],
  branch [(0, leaf 2235), (1, leaf 2236), (3, leaf 2237), (7, leaf 2238), (15, leaf 2239), (31, leaf
    2240)],
  branch [(0, leaf 2279), (1, leaf 2280), (3, leaf 2281), (7, leaf 2282), (15, leaf 2283), (31, leaf
    2284)],
  branch [(0, leaf 2285), (1, leaf 2286), (3, leaf 2287), (7, leaf 2288), (15, leaf 2271)],
  branch [(0, leaf 2249), (1, leaf 2250), (3, leaf 2251), (7, leaf 2252), (15, leaf 2255)],
  branch [(0, leaf 2312), (1, leaf 2313), (2, leaf 2314), (3, leaf 2315), (7, leaf 2316), (15, leaf
    2317)],
  branch [(0, leaf 2318), (1, leaf 2319), (2, leaf 2320), (3, leaf 2321), (7, leaf 2322), (15, leaf
    2292)],
  branch [(0, leaf 2323), (1, leaf 2324), (2, leaf 2325), (3, leaf 2326), (7, leaf 2303), (15, leaf 2327),
    (47, leaf 2328), (111, leaf 2329), (239, branch [(0, leaf 2240), (1, leaf 2241)]), (255, leaf 2261)],
  branch [(0, leaf 2330), (1, leaf 2331), (2, leaf 2332), (3, leaf 2333), (11, leaf 2266)],
  branch [(0, leaf 2334), (1, leaf 2335), (2, leaf 2336), (5, leaf 2337), (13, leaf 2271)],
  branch [(0, leaf 2338), (1, leaf 2339), (128, branch [(0, leaf 2242), (1, leaf 2243), (3, leaf 2244),
    (7, leaf 2245), (15, leaf 2246)]), (129, branch [(0, leaf 2247), (1, leaf 2248)]), (130, branch [(0,
    leaf 2249), (1, leaf 2250)]), (131, branch [(0, leaf 2251), (1, leaf 2252)]), (132, branch [(0, leaf
    2242), (1, leaf 2253)]), (133, branch [(0, leaf 2247), (1, leaf 2254)]), (134, branch [(0, leaf 2255),
    (1, leaf 2250)]), (135, branch [(0, leaf 2256), (1, leaf 2257)]), (136, leaf 2340), (137, leaf 2341),
    (139, leaf 2342), (143, leaf 2343), (144, leaf 2344), (145, leaf 2345), (147, leaf 2346), (151, leaf
    2347), (159, leaf 2348), (160, branch [(0, leaf 2242), (1, leaf 2258)]), (161, branch [(0, leaf 2247),
    (1, leaf 2259)]), (162, branch [(0, leaf 2249), (1, leaf 2250)]), (163, branch [(0, leaf 2251), (1,
    leaf 2252)]), (164, branch [(0, leaf 2242), (1, leaf 2253)]), (165, branch [(0, leaf 2247), (1, leaf
    2254)]), (166, branch [(0, leaf 2255), (1, leaf 2250)]), (167, branch [(0, leaf 2256), (1, leaf
    2257)]), (191, leaf 2349), (192, branch [(0, leaf 2242), (1, leaf 2260)]), (193, branch [(0, leaf
    2247), (1, leaf 2261)]), (194, branch [(0, leaf 2249), (1, leaf 2250)]), (195, branch [(0, leaf 2251),
    (1, leaf 2252)]), (196, branch [(0, leaf 2242), (1, leaf 2253)]), (197, branch [(0, leaf 2247), (1,
    leaf 2254)]), (198, branch [(0, leaf 2255), (1, leaf 2250)]), (199, branch [(0, leaf 2256), (1, leaf
    2257)]), (224, branch [(0, leaf 2242), (1, leaf 2258)]), (225, branch [(0, leaf 2247), (1, leaf
    2259)]), (226, branch [(0, leaf 2249), (1, leaf 2250)]), (227, branch [(0, leaf 2251), (1, leaf
    2252)]), (228, branch [(0, leaf 2242), (1, leaf 2253)]), (229, branch [(0, leaf 2247), (1, leaf
    2254)]), (230, branch [(0, leaf 2255), (1, leaf 2250)]), (231, branch [(0, leaf 2256), (1, leaf
    2257)]), (255, leaf 2350)],
  branch [(0, leaf 2351), (1, leaf 2352), (3, leaf 2353), (7, leaf 2354), (15, leaf 2355), (31, leaf
    2356)],
  branch [(0, leaf 2357), (1, leaf 2358)],
  branch [(0, leaf 2357), (1, leaf 2359), (3, leaf 2360), (7, leaf 2361), (15, leaf 2362), (31, leaf
    2356)],
  branch [(0, leaf 2363), (1, leaf 2364), (3, leaf 2365), (7, leaf 2366)],
  branch [(0, leaf 2367), (1, leaf 2358)],
  branch [(0, leaf 2368), (1, leaf 2369), (3, leaf 2370), (7, leaf 2371), (15, leaf 2372), (31, leaf
    2373)],
  branch [(0, leaf 2374), (1, leaf 2375)],
  branch [(0, leaf 2376), (1, leaf 2377)],
  branch [(0, leaf 2378), (1, leaf 2358)],
  branch [(0, leaf 2379), (1, leaf 2380), (3, leaf 2381), (7, leaf 2382), (15, leaf 2383), (31, leaf
    2384)],
  branch [(0, leaf 2385), (1, leaf 2386), (3, leaf 2387), (7, leaf 2388), (15, leaf 2389), (31, leaf
    2390)],
  branch [(0, leaf 2351), (1, leaf 2352), (3, leaf 2353), (7, leaf 2354), (15, leaf 2355), (31, leaf
    2356)],
  branch [(0, leaf 2391), (1, leaf 2392), (3, leaf 2393), (7, leaf 2394)],
  branch [(0, leaf 2395), (1, leaf 2377)],
  branch [(0, leaf 2357), (1, leaf 2358)],
  branch [(0, leaf 2367), (1, leaf 2358)],
  branch [(0, leaf 2379), (1, leaf 2380), (3, leaf 2381), (7, leaf 2382), (15, leaf 2383), (31, leaf
    2384)],
  branch [(0, leaf 2385), (1, leaf 2386), (3, leaf 2387), (7, leaf 2388), (15, leaf 2389), (31, leaf
    2390)],
  branch [(0, leaf 2351), (1, leaf 2352), (3, leaf 2353), (7, leaf 2354), (15, leaf 2355), (31, leaf
    2356)],
  branch [(0, leaf 2391), (1, leaf 2392), (3, leaf 2393), (7, leaf 2394)],
  branch [(0, leaf 2395), (1, leaf 2377)],
  branch [(0, leaf 2357), (1, leaf 2358)],
  branch [(0, leaf 2391), (1, leaf 2392), (3, leaf 2393), (7, leaf 2396), (15, leaf 2397), (31, leaf
    2398)],
  branch [(0, leaf 2399), (1, leaf 2400)],
  branch [(0, leaf 2401), (1, leaf 2369), (3, leaf 2088), (7, leaf 2402), (15, leaf 2090), (31, leaf
    2373)],
  branch [(0, leaf 2403), (1, leaf 2375)],
  branch [(0, leaf 2404), (1, leaf 2377)],
  branch [(0, leaf 2405), (1, leaf 2358)],
  branch [(0, leaf 2368), (1, leaf 2406), (3, leaf 2370), (7, leaf 2371), (15, leaf 2372), (31, leaf
    2373)],
  branch [(0, leaf 2374), (1, leaf 2375)],
  branch [(0, leaf 2376), (1, leaf 2377)],
  branch [(0, leaf 2378), (1, leaf 2358)],
  branch [(0, leaf 2379), (1, leaf 2380), (3, leaf 2381), (7, leaf 2382), (15, leaf 2383), (31, leaf
    2384)],
  branch [(0, leaf 2385), (1, leaf 2386), (3, leaf 2387), (7, leaf 2388), (15, leaf 2389), (31, leaf
    2390)],
  branch [(0, leaf 2351), (1, leaf 2352), (3, leaf 2353), (7, leaf 2354), (15, leaf 2355), (31, leaf
    2356)],
  branch [(0, leaf 2391), (1, leaf 2392), (3, leaf 2393), (7, leaf 2394)],
  branch [(0, leaf 2395), (1, leaf 2377)],
  branch [(0, leaf 2357), (1, leaf 2358)],
  branch [(0, leaf 2367), (1, leaf 2358)],
  branch [(0, leaf 2407), (1, leaf 2408), (2, leaf 2409)],
  branch [(0, leaf 2410), (1, leaf 2400), (2, leaf 2411)],
  branch [(0, leaf 2412), (1, leaf 2406), (2, leaf 2413), (3, leaf 2414), (7, leaf 2415), (15, leaf 2416),
    (47, leaf 2417), (111, leaf 2418), (239, branch [(0, leaf 2262), (1, leaf 2263)]), (255, leaf 2373)],
  branch [(0, leaf 2419), (1, leaf 2375), (2, leaf 2420)],
  branch [(0, leaf 2421), (1, leaf 2377), (2, leaf 2422)],
  branch [(0, leaf 2423), (1, leaf 2358), (2, leaf 2424)],
  branch [(0, leaf 2425), (1, leaf 2426), (3, leaf 2427), (7, leaf 2428), (15, leaf 2429), (31, leaf
    2430), (63, leaf 2431), (127, leaf 2432), (128, branch [(0, leaf 2264), (1, leaf 2265)]), (130, leaf
    2433), (132, leaf 2434), (136, leaf 2435), (144, leaf 2436), (160, branch [(0, leaf 2264), (1, leaf
    2265)]), (192, branch [(0, leaf 2264), (1, leaf 2265)]), (224, branch [(0, leaf 2264), (1, leaf
    2265)]), (255, leaf 2437)],
  branch [(0, leaf 2438), (1, leaf 2439), (3, leaf 2152), (7, leaf 2153), (15, leaf 2440)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 384) (leaf 0))

private theorem checked384_388 (i : Nat) (hl : 384 ≤ i) (hh : i < 388) :
    checkRoot i = true :=
  checkBlock_sound (start := 384) (count := 4) rfl i hl hh
private theorem checked388_392 (i : Nat) (hl : 388 ≤ i) (hh : i < 392) :
    checkRoot i = true :=
  checkBlock_sound (start := 388) (count := 4) rfl i hl hh
private theorem checked384_392 (i : Nat) (hl : 384 ≤ i) (hh : i < 392) :
    checkRoot i = true :=
  replay_split checked384_388 checked388_392 i hl hh
private theorem checked392_396 (i : Nat) (hl : 392 ≤ i) (hh : i < 396) :
    checkRoot i = true :=
  checkBlock_sound (start := 392) (count := 4) rfl i hl hh
private theorem checked396_400 (i : Nat) (hl : 396 ≤ i) (hh : i < 400) :
    checkRoot i = true :=
  checkBlock_sound (start := 396) (count := 4) rfl i hl hh
private theorem checked392_400 (i : Nat) (hl : 392 ≤ i) (hh : i < 400) :
    checkRoot i = true :=
  replay_split checked392_396 checked396_400 i hl hh
private theorem checked384_400 (i : Nat) (hl : 384 ≤ i) (hh : i < 400) :
    checkRoot i = true :=
  replay_split checked384_392 checked392_400 i hl hh
private theorem checked400_404 (i : Nat) (hl : 400 ≤ i) (hh : i < 404) :
    checkRoot i = true :=
  checkBlock_sound (start := 400) (count := 4) rfl i hl hh
private theorem checked404_408 (i : Nat) (hl : 404 ≤ i) (hh : i < 408) :
    checkRoot i = true :=
  checkBlock_sound (start := 404) (count := 4) rfl i hl hh
private theorem checked400_408 (i : Nat) (hl : 400 ≤ i) (hh : i < 408) :
    checkRoot i = true :=
  replay_split checked400_404 checked404_408 i hl hh
private theorem checked408_412 (i : Nat) (hl : 408 ≤ i) (hh : i < 412) :
    checkRoot i = true :=
  checkBlock_sound (start := 408) (count := 4) rfl i hl hh
private theorem checked412_416 (i : Nat) (hl : 412 ≤ i) (hh : i < 416) :
    checkRoot i = true :=
  checkBlock_sound (start := 412) (count := 4) rfl i hl hh
private theorem checked408_416 (i : Nat) (hl : 408 ≤ i) (hh : i < 416) :
    checkRoot i = true :=
  replay_split checked408_412 checked412_416 i hl hh
private theorem checked400_416 (i : Nat) (hl : 400 ≤ i) (hh : i < 416) :
    checkRoot i = true :=
  replay_split checked400_408 checked408_416 i hl hh
private theorem checked384_416 (i : Nat) (hl : 384 ≤ i) (hh : i < 416) :
    checkRoot i = true :=
  replay_split checked384_400 checked400_416 i hl hh
private theorem checked416_420 (i : Nat) (hl : 416 ≤ i) (hh : i < 420) :
    checkRoot i = true :=
  checkBlock_sound (start := 416) (count := 4) rfl i hl hh
private theorem checked420_424 (i : Nat) (hl : 420 ≤ i) (hh : i < 424) :
    checkRoot i = true :=
  checkBlock_sound (start := 420) (count := 4) rfl i hl hh
private theorem checked416_424 (i : Nat) (hl : 416 ≤ i) (hh : i < 424) :
    checkRoot i = true :=
  replay_split checked416_420 checked420_424 i hl hh
private theorem checked424_428 (i : Nat) (hl : 424 ≤ i) (hh : i < 428) :
    checkRoot i = true :=
  checkBlock_sound (start := 424) (count := 4) rfl i hl hh
private theorem checked428_432 (i : Nat) (hl : 428 ≤ i) (hh : i < 432) :
    checkRoot i = true :=
  checkBlock_sound (start := 428) (count := 4) rfl i hl hh
private theorem checked424_432 (i : Nat) (hl : 424 ≤ i) (hh : i < 432) :
    checkRoot i = true :=
  replay_split checked424_428 checked428_432 i hl hh
private theorem checked416_432 (i : Nat) (hl : 416 ≤ i) (hh : i < 432) :
    checkRoot i = true :=
  replay_split checked416_424 checked424_432 i hl hh
private theorem checked432_436 (i : Nat) (hl : 432 ≤ i) (hh : i < 436) :
    checkRoot i = true :=
  checkBlock_sound (start := 432) (count := 4) rfl i hl hh
private theorem checked436_440 (i : Nat) (hl : 436 ≤ i) (hh : i < 440) :
    checkRoot i = true :=
  checkBlock_sound (start := 436) (count := 4) rfl i hl hh
private theorem checked432_440 (i : Nat) (hl : 432 ≤ i) (hh : i < 440) :
    checkRoot i = true :=
  replay_split checked432_436 checked436_440 i hl hh
private theorem checked440_444 (i : Nat) (hl : 440 ≤ i) (hh : i < 444) :
    checkRoot i = true :=
  checkBlock_sound (start := 440) (count := 4) rfl i hl hh
private theorem checked444_448 (i : Nat) (hl : 444 ≤ i) (hh : i < 448) :
    checkRoot i = true :=
  checkBlock_sound (start := 444) (count := 4) rfl i hl hh
private theorem checked440_448 (i : Nat) (hl : 440 ≤ i) (hh : i < 448) :
    checkRoot i = true :=
  replay_split checked440_444 checked444_448 i hl hh
private theorem checked432_448 (i : Nat) (hl : 432 ≤ i) (hh : i < 448) :
    checkRoot i = true :=
  replay_split checked432_440 checked440_448 i hl hh
private theorem checked416_448 (i : Nat) (hl : 416 ≤ i) (hh : i < 448) :
    checkRoot i = true :=
  replay_split checked416_432 checked432_448 i hl hh
private theorem checked384_448 (i : Nat) (hl : 384 ≤ i) (hh : i < 448) :
    checkRoot i = true :=
  replay_split checked384_416 checked416_448 i hl hh
private theorem checked448_452 (i : Nat) (hl : 448 ≤ i) (hh : i < 452) :
    checkRoot i = true :=
  checkBlock_sound (start := 448) (count := 4) rfl i hl hh
private theorem checked452_456 (i : Nat) (hl : 452 ≤ i) (hh : i < 456) :
    checkRoot i = true :=
  checkBlock_sound (start := 452) (count := 4) rfl i hl hh
private theorem checked448_456 (i : Nat) (hl : 448 ≤ i) (hh : i < 456) :
    checkRoot i = true :=
  replay_split checked448_452 checked452_456 i hl hh
private theorem checked456_460 (i : Nat) (hl : 456 ≤ i) (hh : i < 460) :
    checkRoot i = true :=
  checkBlock_sound (start := 456) (count := 4) rfl i hl hh
private theorem checked460_464 (i : Nat) (hl : 460 ≤ i) (hh : i < 464) :
    checkRoot i = true :=
  checkBlock_sound (start := 460) (count := 4) rfl i hl hh
private theorem checked456_464 (i : Nat) (hl : 456 ≤ i) (hh : i < 464) :
    checkRoot i = true :=
  replay_split checked456_460 checked460_464 i hl hh
private theorem checked448_464 (i : Nat) (hl : 448 ≤ i) (hh : i < 464) :
    checkRoot i = true :=
  replay_split checked448_456 checked456_464 i hl hh
private theorem checked464_468 (i : Nat) (hl : 464 ≤ i) (hh : i < 468) :
    checkRoot i = true :=
  checkBlock_sound (start := 464) (count := 4) rfl i hl hh
private theorem checked468_472 (i : Nat) (hl : 468 ≤ i) (hh : i < 472) :
    checkRoot i = true :=
  checkBlock_sound (start := 468) (count := 4) rfl i hl hh
private theorem checked464_472 (i : Nat) (hl : 464 ≤ i) (hh : i < 472) :
    checkRoot i = true :=
  replay_split checked464_468 checked468_472 i hl hh
private theorem checked472_476 (i : Nat) (hl : 472 ≤ i) (hh : i < 476) :
    checkRoot i = true :=
  checkBlock_sound (start := 472) (count := 4) rfl i hl hh
private theorem checked476_480 (i : Nat) (hl : 476 ≤ i) (hh : i < 480) :
    checkRoot i = true :=
  checkBlock_sound (start := 476) (count := 4) rfl i hl hh
private theorem checked472_480 (i : Nat) (hl : 472 ≤ i) (hh : i < 480) :
    checkRoot i = true :=
  replay_split checked472_476 checked476_480 i hl hh
private theorem checked464_480 (i : Nat) (hl : 464 ≤ i) (hh : i < 480) :
    checkRoot i = true :=
  replay_split checked464_472 checked472_480 i hl hh
private theorem checked448_480 (i : Nat) (hl : 448 ≤ i) (hh : i < 480) :
    checkRoot i = true :=
  replay_split checked448_464 checked464_480 i hl hh
private theorem checked480_484 (i : Nat) (hl : 480 ≤ i) (hh : i < 484) :
    checkRoot i = true :=
  checkBlock_sound (start := 480) (count := 4) rfl i hl hh
private theorem checked484_488 (i : Nat) (hl : 484 ≤ i) (hh : i < 488) :
    checkRoot i = true :=
  checkBlock_sound (start := 484) (count := 4) rfl i hl hh
private theorem checked480_488 (i : Nat) (hl : 480 ≤ i) (hh : i < 488) :
    checkRoot i = true :=
  replay_split checked480_484 checked484_488 i hl hh
private theorem checked488_492 (i : Nat) (hl : 488 ≤ i) (hh : i < 492) :
    checkRoot i = true :=
  checkBlock_sound (start := 488) (count := 4) rfl i hl hh
private theorem checked492_496 (i : Nat) (hl : 492 ≤ i) (hh : i < 496) :
    checkRoot i = true :=
  checkBlock_sound (start := 492) (count := 4) rfl i hl hh
private theorem checked488_496 (i : Nat) (hl : 488 ≤ i) (hh : i < 496) :
    checkRoot i = true :=
  replay_split checked488_492 checked492_496 i hl hh
private theorem checked480_496 (i : Nat) (hl : 480 ≤ i) (hh : i < 496) :
    checkRoot i = true :=
  replay_split checked480_488 checked488_496 i hl hh
private theorem checked496_500 (i : Nat) (hl : 496 ≤ i) (hh : i < 500) :
    checkRoot i = true :=
  checkBlock_sound (start := 496) (count := 4) rfl i hl hh
private theorem checked500_504 (i : Nat) (hl : 500 ≤ i) (hh : i < 504) :
    checkRoot i = true :=
  checkBlock_sound (start := 500) (count := 4) rfl i hl hh
private theorem checked496_504 (i : Nat) (hl : 496 ≤ i) (hh : i < 504) :
    checkRoot i = true :=
  replay_split checked496_500 checked500_504 i hl hh
private theorem checked504_508 (i : Nat) (hl : 504 ≤ i) (hh : i < 508) :
    checkRoot i = true :=
  checkBlock_sound (start := 504) (count := 4) rfl i hl hh
private theorem checked508_512 (i : Nat) (hl : 508 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  checkBlock_sound (start := 508) (count := 4) rfl i hl hh
private theorem checked504_512 (i : Nat) (hl : 504 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  replay_split checked504_508 checked508_512 i hl hh
private theorem checked496_512 (i : Nat) (hl : 496 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  replay_split checked496_504 checked504_512 i hl hh
private theorem checked480_512 (i : Nat) (hl : 480 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  replay_split checked480_496 checked496_512 i hl hh
private theorem checked448_512 (i : Nat) (hl : 448 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  replay_split checked448_480 checked480_512 i hl hh
private theorem checked384_512 (i : Nat) (hl : 384 ≤ i) (hh : i < 512) :
    checkRoot i = true :=
  replay_split checked384_448 checked448_512 i hl hh

theorem covered (i : Nat) (hl : 384 ≤ i)
    (hh : i < 512) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked384_512 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0384
