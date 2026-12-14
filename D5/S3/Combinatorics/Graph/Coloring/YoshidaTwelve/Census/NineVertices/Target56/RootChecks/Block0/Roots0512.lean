/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0512
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots0512.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0512

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 2441), (1, leaf 2442)],
  branch [(0, leaf 2443), (1, leaf 2444)],
  branch [(0, leaf 2445), (1, leaf 2446), (3, leaf 2146), (7, leaf 2147), (15, leaf 2447)],
  branch [(0, leaf 2448), (1, leaf 2449)],
  branch [(0, leaf 2450), (1, leaf 2442)],
  branch [(0, leaf 2438), (1, leaf 2439), (3, leaf 2152), (7, leaf 2153), (15, leaf 2440)],
  branch [(0, leaf 2441), (1, leaf 2442)],
  branch [(0, leaf 2443), (1, leaf 2444)],
  branch [(0, leaf 2438), (1, leaf 2439), (3, leaf 2152), (7, leaf 2153), (15, leaf 2440)],
  branch [(0, leaf 2441), (1, leaf 2442)],
  branch [(0, leaf 2443), (1, leaf 2444)],
  branch [(0, leaf 2445), (1, leaf 2446), (3, leaf 2146), (7, leaf 2147), (15, leaf 2447)],
  branch [(0, leaf 2451), (1, leaf 2452), (3, leaf 2453), (7, leaf 2454), (15, leaf 2455)],
  branch [(0, leaf 2192), (1, leaf 2456)],
  branch [(0, leaf 2194), (1, leaf 2449)],
  branch [(0, leaf 2450), (1, leaf 2442)],
  branch [(0, leaf 2448), (1, leaf 2449)],
  branch [(0, leaf 2457), (1, leaf 2442), (2, leaf 2458)],
  branch [(0, leaf 2438), (1, leaf 2439), (3, leaf 2152), (7, leaf 2153), (15, leaf 2440)],
  branch [(0, leaf 2441), (1, leaf 2442)],
  branch [(0, leaf 2443), (1, leaf 2444)],
  branch [(0, leaf 2201), (1, leaf 2459), (2, leaf 2203)],
  branch [(0, leaf 2460), (1, leaf 2456), (2, leaf 2461)],
  branch [(0, leaf 2204), (1, leaf 2449), (2, leaf 2206)],
  branch [(0, leaf 2457), (1, leaf 2442), (2, leaf 2458)],
  branch [(0, leaf 2214), (1, leaf 2462), (3, leaf 2463), (128, branch [(0, leaf 2266), (1, leaf 2267)]),
    (130, leaf 2464), (132, leaf 2465), (136, leaf 2466), (144, leaf 2225), (160, branch [(0, leaf 2266),
    (1, leaf 2267)]), (192, branch [(0, leaf 2266), (1, leaf 2267)]), (224, branch [(0, leaf 2266), (1,
    leaf 2267)])],
  branch [(0, leaf 2467), (1, leaf 1918), (3, leaf 2468), (7, leaf 2469), (15, leaf 2470), (31, leaf
    1922)],
  branch [(0, leaf 1923), (1, leaf 1924), (3, leaf 2471), (7, leaf 2472), (15, leaf 1927)],
  branch [(0, leaf 2473), (1, leaf 2474), (3, leaf 2475), (7, leaf 2476), (15, leaf 2477), (31, leaf
    2478), (63, leaf 2479), (127, leaf 2480), (255, branch [(0, leaf 2268), (1, leaf 2158)])],
  branch [(0, leaf 2481), (1, leaf 2482), (3, leaf 2483), (7, leaf 2484), (15, leaf 2485), (31, leaf
    2486), (35, leaf 2487), (39, leaf 2488), (47, leaf 2489), (63, leaf 2490), (95, leaf 2491), (99, leaf
    2492), (103, leaf 2493), (111, leaf 2494), (127, leaf 2495), (191, leaf 2496), (223, leaf 2497), (227,
    leaf 2498), (231, leaf 2499), (239, leaf 2500), (255, branch [(0, leaf 2269), (1, leaf 2270), (3, leaf
    2271), (7, leaf 2162)])],
  branch [(0, leaf 2501), (1, leaf 2502), (3, leaf 2503), (7, leaf 2504), (15, leaf 2505), (31, leaf
    2506)],
  branch [(0, leaf 1938), (1, leaf 1939), (3, leaf 1940), (7, leaf 1941), (15, leaf 1942)],
  branch [(0, leaf 2507), (1, leaf 2508), (3, leaf 2509), (7, leaf 2510), (15, leaf 2511), (31, leaf
    1922)],
  branch [(0, leaf 1948), (1, leaf 1949), (3, leaf 2512), (7, leaf 2513), (15, leaf 1927)],
  branch [(0, leaf 2514), (1, leaf 2515), (2, leaf 2516), (3, leaf 2517), (5, leaf 2518), (6, leaf 2519),
    (7, leaf 2520), (15, leaf 2521), (31, leaf 2522), (35, leaf 2487), (37, leaf 2523), (38, leaf 2524),
    (39, leaf 2525), (63, leaf 2526), (99, leaf 2492), (101, leaf 2527), (102, leaf 2528), (103, leaf
    2529), (127, leaf 2530), (227, leaf 2498), (229, leaf 2531), (230, leaf 2532), (231, leaf 2533), (255,
    branch [(0, leaf 2272), (1, leaf 2158)])],
  branch [(0, leaf 2533), (8, leaf 2534), (9, leaf 2535), (11, leaf 2536), (15, leaf 2537), (31, leaf
    1937)],
  branch [(0, leaf 2501), (1, leaf 2502), (3, leaf 2503), (7, leaf 2504), (15, leaf 1908)],
  branch [(0, leaf 2538), (1, leaf 1957), (2, leaf 2539), (3, leaf 2540), (5, leaf 1960), (6, leaf 1961),
    (7, leaf 1962), (15, leaf 1964), (35, leaf 2541), (99, leaf 2542), (227, leaf 2543)],
  branch [(0, leaf 2544), (1, leaf 2545), (2, leaf 2546), (3, leaf 2547), (7, leaf 1971), (15, leaf 1973),
    (33, leaf 2548), (34, leaf 2549), (35, leaf 2550), (47, leaf 1974), (97, leaf 2551), (98, leaf 2552),
    (99, leaf 2553), (111, leaf 1979), (225, leaf 2554), (226, leaf 2555), (227, leaf 2556), (239, branch
    [(0, leaf 2163), (1, leaf 2164)]), (255, leaf 1922)],
  branch [(0, leaf 2557), (1, leaf 2558), (2, leaf 2559), (3, leaf 2560), (5, leaf 2561), (6, leaf 2562),
    (7, leaf 2563), (11, leaf 2536), (13, leaf 1927)],
  branch [(0, leaf 2564), (1, leaf 1977), (3, leaf 2565), (35, leaf 2566), (99, leaf 2567), (128, branch
    [(0, leaf 2273), (1, leaf 2274), (3, leaf 2275), (7, leaf 2276), (15, leaf 2169)]), (129, branch [(0,
    leaf 2277), (1, leaf 2278), (3, leaf 2279), (7, leaf 2173)]), (130, branch [(0, leaf 2280), (1, leaf
    2281), (3, leaf 2282), (7, leaf 2177)]), (131, branch [(0, leaf 2283), (1, leaf 2284), (3, leaf 2285),
    (7, leaf 2181)]), (132, branch [(0, leaf 2273), (1, leaf 2182)]), (133, branch [(0, leaf 2183), (1,
    leaf 2184)]), (134, branch [(0, leaf 2286), (1, leaf 2182)]), (135, branch [(0, leaf 2186), (1, leaf
    2187)]), (136, branch [(0, leaf 2273), (1, leaf 2188)]), (137, branch [(0, leaf 2277), (1, leaf
    2189)]), (138, branch [(0, leaf 2280), (1, leaf 2188)]), (139, branch [(0, leaf 2190), (1, leaf
    2191)]), (140, leaf 1980), (141, leaf 1981), (143, leaf 1982), (144, branch [(0, leaf 2273), (1, leaf
    2192)]), (145, branch [(0, leaf 2277), (1, leaf 2193)]), (146, branch [(0, leaf 2280), (1, leaf
    2192)]), (147, branch [(0, leaf 2283), (1, leaf 2194)]), (148, leaf 1983), (149, leaf 1984), (151,
    leaf 1985), (152, leaf 1986), (153, leaf 1987), (155, leaf 1988), (159, leaf 2568), (160, branch [(0,
    leaf 2273), (1, leaf 2274), (3, leaf 2275), (7, leaf 2195)]), (161, branch [(0, leaf 2277), (1, leaf
    2278), (3, leaf 2279), (7, leaf 2173)]), (162, branch [(0, leaf 2280), (1, leaf 2281), (3, leaf 2282),
    (7, leaf 2177)]), (163, branch [(0, leaf 2283), (1, leaf 2284), (3, leaf 2287), (7, leaf 2181)]),
    (164, branch [(0, leaf 2273), (1, leaf 2182)]), (165, branch [(0, leaf 2183), (1, leaf 2184)]), (166,
    branch [(0, leaf 2286), (1, leaf 2182)]), (167, branch [(0, leaf 2186), (1, leaf 2187)]), (168, branch
    [(0, leaf 2273), (1, leaf 2188)]), (169, branch [(0, leaf 2277), (1, leaf 2189)]), (170, branch [(0,
    leaf 2280), (1, leaf 2188)]), (171, branch [(0, leaf 2190), (1, leaf 2191)]), (176, branch [(0, leaf
    2273), (1, leaf 2192)]), (177, branch [(0, leaf 2277), (1, leaf 2193)]), (178, branch [(0, leaf 2280),
    (1, leaf 2192)]), (179, branch [(0, leaf 2283), (1, leaf 2194)]), (192, branch [(0, leaf 2273), (1,
    leaf 2274), (3, leaf 2275), (7, leaf 2196)]), (193, branch [(0, leaf 2277), (1, leaf 2278), (3, leaf
    2279), (7, leaf 2173)]), (194, branch [(0, leaf 2280), (1, leaf 2281), (3, leaf 2282), (7, leaf
    2177)]), (195, branch [(0, leaf 2283), (1, leaf 2284), (3, leaf 2285), (7, leaf 2181)]), (196, branch
    [(0, leaf 2273), (1, leaf 2182)]), (197, branch [(0, leaf 2183), (1, leaf 2184)]), (198, branch [(0,
    leaf 2286), (1, leaf 2182)]), (199, branch [(0, leaf 2186), (1, leaf 2187)]), (200, branch [(0, leaf
    2273), (1, leaf 2188)]), (201, branch [(0, leaf 2277), (1, leaf 2189)]), (202, branch [(0, leaf 2280),
    (1, leaf 2188)]), (203, branch [(0, leaf 2190), (1, leaf 2191)]), (208, branch [(0, leaf 2273), (1,
    leaf 2192)]), (209, branch [(0, leaf 2277), (1, leaf 2193)]), (210, branch [(0, leaf 2280), (1, leaf
    2192)]), (211, branch [(0, leaf 2283), (1, leaf 2194)]), (224, branch [(0, leaf 2273), (1, leaf 2274),
    (3, leaf 2275), (7, leaf 2195)]), (225, branch [(0, leaf 2277), (1, leaf 2278), (3, leaf 2279), (7,
    leaf 2173)]), (226, branch [(0, leaf 2280), (1, leaf 2281), (3, leaf 2282), (7, leaf 2177)]), (227,
    branch [(0, leaf 2283), (1, leaf 2284), (3, leaf 2288), (7, leaf 2181)]), (228, branch [(0, leaf
    2273), (1, leaf 2182)]), (229, branch [(0, leaf 2183), (1, leaf 2184)]), (230, branch [(0, leaf 2286),
    (1, leaf 2182)]), (231, branch [(0, leaf 2186), (1, leaf 2187)]), (232, branch [(0, leaf 2273), (1,
    leaf 2188)]), (233, branch [(0, leaf 2277), (1, leaf 2189)]), (234, branch [(0, leaf 2280), (1, leaf
    2188)]), (235, branch [(0, leaf 2190), (1, leaf 2191)]), (240, branch [(0, leaf 2273), (1, leaf
    2192)]), (241, branch [(0, leaf 2277), (1, leaf 2193)]), (242, branch [(0, leaf 2280), (1, leaf
    2192)]), (243, branch [(0, leaf 2283), (1, leaf 2194)])],
  branch [(0, leaf 2041), (1, leaf 2569), (3, leaf 2043), (7, leaf 2044), (15, leaf 2570), (31, leaf
    2046)],
  branch [(0, leaf 2047), (1, leaf 2048), (3, leaf 2049), (7, leaf 2050), (15, leaf 2051)],
  branch [(0, leaf 2052), (1, leaf 2053), (3, leaf 2054), (7, leaf 2055), (15, leaf 2016)],
  branch [(0, leaf 2571), (1, leaf 2572), (3, leaf 2573), (7, leaf 2574), (15, leaf 2575), (31, leaf
    2058), (63, leaf 2059), (127, leaf 2576), (255, branch [(0, leaf 2289), (1, leaf 2200)])],
  branch [(0, leaf 2060), (1, leaf 2577), (3, leaf 2578), (7, leaf 2579), (15, leaf 2580), (31, leaf
    2065)],
  branch [(0, leaf 2066), (1, leaf 2581), (3, leaf 2582), (7, leaf 2098), (15, leaf 2583), (31, leaf
    2071)],
  branch [(0, leaf 2006), (1, leaf 2007), (3, leaf 2008), (7, leaf 2102), (15, leaf 2584), (31, leaf
    2011)],
  branch [(0, leaf 2030), (1, leaf 2585), (3, leaf 2586), (7, leaf 2587), (15, leaf 2072)],
  branch [(0, leaf 2025), (1, leaf 2026), (3, leaf 2027), (7, leaf 2028), (15, leaf 2016)],
  branch [(0, leaf 2073), (1, leaf 2588), (3, leaf 2589), (7, leaf 2590), (15, leaf 2591), (31, leaf
    2078), (39, leaf 2592), (63, leaf 2079), (103, leaf 2593), (127, leaf 2080), (231, leaf 2594), (255,
    branch [(0, leaf 2206), (1, leaf 2207)])],
  branch [(0, leaf 1990), (1, leaf 1991), (3, leaf 1992), (7, leaf 2595), (15, leaf 2596), (31, leaf
    1995), (39, leaf 2597), (63, leaf 1996), (103, leaf 2598), (127, leaf 1997), (231, leaf 2599), (255,
    branch [(0, leaf 2197), (1, leaf 2198)])],
  branch [(0, leaf 2030), (1, leaf 2122), (3, leaf 2586), (7, leaf 2587), (15, leaf 2600), (31, leaf
    2071)],
  branch [(0, leaf 2012), (1, leaf 2013), (3, leaf 2014), (7, leaf 2015), (15, leaf 2038), (31, leaf
    2011)],
  branch [(0, leaf 2025), (1, leaf 2026), (3, leaf 2027), (7, leaf 2028), (15, leaf 2016)],
  branch [(0, leaf 2081), (1, leaf 2082), (3, leaf 2083), (7, leaf 2084), (15, leaf 2085)],
  branch [(0, leaf 2086), (1, leaf 2087), (3, leaf 2601), (7, leaf 2089), (15, leaf 2602), (31, leaf
    2046)],
  branch [(0, leaf 2091), (1, leaf 2577), (3, leaf 2093), (7, leaf 2579), (15, leaf 2051)],
  branch [(0, leaf 2095), (1, leaf 2096), (3, leaf 2582), (7, leaf 2098), (15, leaf 2072)],
  branch [(0, leaf 2099), (1, leaf 2100), (3, leaf 2101), (7, leaf 2102), (15, leaf 2016)],
  branch [(0, leaf 2603), (1, leaf 2604), (2, leaf 2605), (3, leaf 2606), (5, leaf 2607), (6, leaf 2608),
    (7, leaf 2609), (15, leaf 2610), (31, leaf 2105), (35, leaf 2611), (37, leaf 2612), (38, leaf 2613),
    (39, leaf 2614), (63, leaf 2106), (99, leaf 2615), (101, leaf 2616), (102, leaf 2617), (103, leaf
    2618), (127, leaf 2619), (227, leaf 2620), (229, leaf 2621), (230, leaf 2622), (231, leaf 2623), (255,
    branch [(0, leaf 2290), (1, leaf 2200)])],
  branch [(0, leaf 2623), (8, leaf 2060), (9, leaf 2122), (11, leaf 2116), (15, leaf 2624), (31, leaf
    2065)],
  branch [(0, leaf 2006), (1, leaf 2007), (3, leaf 2008), (7, leaf 2130), (15, leaf 2625), (31, leaf
    2011)],
  branch [(0, leaf 2030), (1, leaf 2122), (3, leaf 2586), (7, leaf 2587), (15, leaf 2072)],
  branch [(0, leaf 2012), (1, leaf 2013), (3, leaf 2014), (7, leaf 2015), (15, leaf 2016)],
  branch [(0, leaf 2107), (1, leaf 2108), (2, leaf 2109), (3, leaf 2110), (7, leaf 2111), (15, leaf
    2112)],
  branch [(0, leaf 2113), (1, leaf 2114), (2, leaf 2115), (3, leaf 2116), (7, leaf 2117), (15, leaf 2118),
    (47, leaf 2119), (111, leaf 2132), (239, branch [(0, leaf 2208), (1, leaf 2209)]), (255, leaf 2046)],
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
  branch [(0, leaf 2179), (1, leaf 2180), (3, leaf 2181), (7, leaf 2626), (15, leaf 2627), (31, leaf
    2184)],
  branch [(0, leaf 2185), (1, leaf 2186)],
  branch [(0, leaf 2150), (1, leaf 2151), (3, leaf 2628), (7, leaf 2629), (15, leaf 2630), (31, leaf
    2155)],
  branch [(0, leaf 2200), (1, leaf 2188), (3, leaf 2189), (7, leaf 2190), (15, leaf 2631), (31, leaf
    2163)],
  branch [(0, leaf 2144), (1, leaf 2145), (3, leaf 2632), (7, leaf 2156)],
  branch [(0, leaf 2200), (1, leaf 2158)],
  branch [(0, leaf 2633), (1, leaf 2174)],
  branch [(0, leaf 2192), (1, leaf 2193)],
  branch [(0, leaf 2194), (1, leaf 2195), (3, leaf 2196), (7, leaf 2197), (15, leaf 2198), (31, leaf
    2184)],
  branch [(0, leaf 2199), (1, leaf 2186)],
  branch [(0, leaf 2200), (1, leaf 2158)],
  branch [(0, leaf 2150), (1, leaf 2151), (3, leaf 2634), (7, leaf 2629), (15, leaf 2630), (31, leaf
    2155)],
  branch [(0, leaf 2144), (1, leaf 2145), (3, leaf 2632), (7, leaf 2156)],
  branch [(0, leaf 2635), (1, leaf 2158), (2, leaf 2636)],
  branch [(0, leaf 2201), (1, leaf 2202), (2, leaf 2203)],
  branch [(0, leaf 2637), (1, leaf 2205), (2, leaf 2206), (3, leaf 2207), (7, leaf 2208), (15, leaf 2209),
    (47, leaf 2210), (111, leaf 2638), (239, branch [(0, leaf 2230), (1, leaf 2231)]), (255, leaf 2184)],
  branch [(0, leaf 2212), (1, leaf 2186), (2, leaf 2213)],
  branch [(0, leaf 2639), (1, leaf 2215), (3, leaf 2216), (7, leaf 2217), (15, leaf 2218), (31, leaf
    2219), (63, leaf 2220), (127, leaf 2221), (128, branch [(0, leaf 2291), (1, leaf 2233)]), (130, leaf
    2222), (132, leaf 2223), (136, leaf 2224), (144, leaf 2225), (160, branch [(0, leaf 2291), (1, leaf
    2233)]), (192, branch [(0, leaf 2291), (1, leaf 2233)]), (224, branch [(0, leaf 2291), (1, leaf
    2233)]), (255, leaf 2226)],
  branch [(0, leaf 2640), (1, leaf 2641), (3, leaf 2642), (7, leaf 2643), (15, leaf 2644), (31, leaf
    2645)],
  branch [(0, leaf 2646), (1, leaf 2647)],
  branch [(0, leaf 2648), (1, leaf 2649)],
  branch [(0, leaf 2650), (1, leaf 2651), (3, leaf 2652), (7, leaf 2653), (15, leaf 2654), (31, leaf
    2645)],
  branch [(0, leaf 2646), (1, leaf 2647)],
  branch [(0, leaf 2655), (1, leaf 2656)],
  branch [(0, leaf 2640), (1, leaf 2641), (3, leaf 2642), (7, leaf 2643), (15, leaf 2657), (31, leaf
    2645)],
  branch [(0, leaf 2658), (1, leaf 2647), (2, leaf 2659)],
  branch [(0, leaf 2660), (1, leaf 2661), (2, leaf 2662)],
  branch [(0, leaf 2663), (1, leaf 2649), (2, leaf 2664)],
  branch [(0, leaf 2665), (1, leaf 2666), (2, leaf 2667), (3, leaf 2668), (7, leaf 2669), (15, leaf 2670),
    (47, leaf 2671), (111, leaf 2672), (239, branch [(0, leaf 2292), (1, leaf 2293)]), (255, leaf 2645)],
  branch [(0, leaf 2658), (1, leaf 2647), (2, leaf 2659)],
  branch [(0, leaf 2673), (1, leaf 2656), (2, leaf 2674)],
  branch [(0, leaf 2675), (1, leaf 2676), (3, leaf 2677), (7, leaf 2678), (128, branch [(0, leaf 2294),
    (1, leaf 2295)]), (130, leaf 2679), (132, leaf 2680), (136, leaf 2681), (144, leaf 2682), (160, branch
    [(0, leaf 2294), (1, leaf 2295)]), (192, branch [(0, leaf 2294), (1, leaf 2295)]), (224, branch [(0,
    leaf 2294), (1, leaf 2295)])],
  branch [(0, leaf 2401), (1, leaf 2683)],
  branch [(0, leaf 2684), (1, leaf 2685)],
  branch [(0, leaf 2686), (1, leaf 2687)],
  branch [(0, leaf 2688), (1, leaf 2689), (3, leaf 2690), (7, leaf 2382), (15, leaf 2691)],
  branch [(0, leaf 2692), (1, leaf 2693)],
  branch [(0, leaf 2401), (1, leaf 2683)],
  branch [(0, leaf 2694), (1, leaf 2685)],
  branch [(0, leaf 2405), (1, leaf 2687)],
  branch [(0, leaf 2695), (1, leaf 2683), (2, leaf 2696)],
  branch [(0, leaf 2684), (1, leaf 2685)],
  branch [(0, leaf 2686), (1, leaf 2687)],
  branch [(0, leaf 2688), (1, leaf 2689), (3, leaf 2690), (7, leaf 2382), (15, leaf 2691)],
  branch [(0, leaf 2697), (1, leaf 2698), (2, leaf 2409)],
  branch [(0, leaf 2699), (1, leaf 2693), (2, leaf 2700)],
  branch [(0, leaf 2695), (1, leaf 2683), (2, leaf 2696)],
  branch [(0, leaf 2701), (1, leaf 2685), (4, leaf 2702)],
  branch [(0, leaf 2703), (1, leaf 2687), (2, leaf 2704)],
  branch [(0, leaf 2705), (1, leaf 2706), (3, leaf 2707), (128, branch [(0, leaf 2296), (1, leaf 2297)]),
    (130, leaf 2708), (132, leaf 2709), (136, leaf 2710), (144, leaf 2711), (160, branch [(0, leaf 2296),
    (1, leaf 2297)]), (192, branch [(0, leaf 2296), (1, leaf 2297)]), (224, branch [(0, leaf 2296), (1,
    leaf 2297)])],
  branch [(0, leaf 2712), (1, leaf 2713), (3, leaf 2714), (7, leaf 2715), (15, leaf 2716), (31, leaf
    2261)],
  branch [(0, leaf 2717), (1, leaf 2718), (3, leaf 2719), (7, leaf 2720), (15, leaf 2266)],
  branch [(0, leaf 2289), (1, leaf 2082), (3, leaf 2290), (7, leaf 2291), (15, leaf 2292)],
  branch [(0, leaf 2721), (1, leaf 2087), (3, leaf 2722), (7, leaf 2715), (15, leaf 2723), (31, leaf
    2261)],
  branch [(0, leaf 2724), (1, leaf 2577), (3, leaf 2315), (7, leaf 2725), (15, leaf 2266)],
  branch [(0, leaf 2300), (1, leaf 2096), (3, leaf 2582), (7, leaf 2302), (15, leaf 2271)],
  branch [(0, leaf 2712), (1, leaf 2713), (3, leaf 2714), (7, leaf 2726), (15, leaf 2727), (31, leaf
    2261)],
  branch [(0, leaf 2717), (1, leaf 2718), (3, leaf 2321), (7, leaf 2720), (15, leaf 2266)]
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

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots0512
