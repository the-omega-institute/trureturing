/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1920
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1920.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1920

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5381), (1, leaf 5382)],
  branch [(0, leaf 5373), (1, leaf 5374), (3, leaf 5375)],
  branch [(0, leaf 5362), (1, leaf 5376)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5384), (128, leaf 5385), (129, leaf 5386), (131, leaf 5387)],
  branch [(0, leaf 5388), (1, leaf 5389), (3, leaf 5390), (7, leaf 5391), (15, leaf 5392)],
  branch [(0, leaf 5393), (1, leaf 5394), (3, leaf 5395), (7, leaf 5396), (15, leaf 5397)],
  branch [(0, leaf 5398), (1, leaf 5399), (3, leaf 5400), (7, leaf 5401), (15, leaf 5402)],
  branch [(0, leaf 5403), (1, leaf 5404)],
  branch [(0, leaf 5405), (1, leaf 5406), (3, leaf 5407), (7, leaf 5408), (15, leaf 5402)],
  branch [(0, leaf 5409), (1, leaf 5410)],
  branch [(0, leaf 5411), (1, leaf 5412), (3, leaf 5413), (7, leaf 5414), (15, leaf 5392)],
  branch [(0, leaf 5415), (1, leaf 5416)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5388), (1, leaf 5389), (3, leaf 5390), (7, leaf 5391), (15, leaf 5392)],
  branch [(0, leaf 5415), (1, leaf 5416)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5419), (1, leaf 5404)],
  branch [(0, leaf 5393), (1, leaf 5394), (3, leaf 5395), (7, leaf 5396), (15, leaf 5397)],
  branch [(0, leaf 5420), (1, leaf 5399), (3, leaf 5400), (7, leaf 5421), (15, leaf 5402)],
  branch [(0, leaf 5405), (1, leaf 5418)],
  branch [(0, leaf 5393), (1, leaf 5394), (3, leaf 5395), (7, leaf 5396), (15, leaf 5397)],
  branch [(0, leaf 5422), (1, leaf 5399), (2, leaf 5423), (3, leaf 5400), (7, leaf 5424), (15, leaf
    5402)],
  branch [(0, leaf 5425), (1, leaf 5426)],
  branch [(0, leaf 5409), (1, leaf 5410)],
  branch [(0, leaf 5427), (1, leaf 5412), (3, leaf 5413), (7, leaf 5428), (15, leaf 5392)],
  branch [(0, leaf 5415), (1, leaf 5416)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5409), (1, leaf 5410)],
  branch [(0, leaf 5411), (1, leaf 5429), (3, leaf 5430), (7, leaf 5431), (15, leaf 5392)],
  branch [(0, leaf 5415), (1, leaf 5416)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5388), (1, leaf 5389), (3, leaf 5390), (7, leaf 5391), (15, leaf 5392)],
  branch [(0, leaf 5415), (1, leaf 5416)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5419), (1, leaf 5404)],
  branch [(0, leaf 5393), (1, leaf 5394), (3, leaf 5395), (7, leaf 5396), (15, leaf 5397)],
  branch [(0, leaf 5422), (1, leaf 5399), (2, leaf 5423), (3, leaf 5400), (7, leaf 5424), (15, leaf
    5402)],
  branch [(0, leaf 5405), (1, leaf 5418)],
  branch [(0, leaf 5432), (1, leaf 5433)],
  branch [(0, leaf 5425), (1, leaf 5426)],
  branch [(0, leaf 5409), (1, leaf 5410)],
  branch [(0, leaf 5434), (1, leaf 5429), (2, leaf 5435), (3, leaf 5430), (7, leaf 5436), (23, leaf 5437),
    (55, leaf 5438), (119, leaf 5439), (247, branch [(0, leaf 2886), (1, leaf 2887)]), (255, leaf 5392)],
  branch [(0, leaf 5415), (1, leaf 5416)],
  branch [(0, leaf 5417), (1, leaf 5418)],
  branch [(0, leaf 5440), (128, branch [(0, leaf 2888), (1, leaf 2889)]), (129, leaf 5441), (130, leaf
    5442), (131, leaf 5443), (132, leaf 5444), (135, leaf 5445), (136, leaf 5446), (144, leaf 5447), (160,
    leaf 5448), (192, leaf 5449)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5452), (1, leaf 5453)],
  branch [(0, leaf 5454), (1, leaf 5455), (3, leaf 5456)],
  branch [(0, leaf 5454), (1, leaf 5455), (3, leaf 5456)],
  branch [(0, leaf 5457), (1, leaf 5458)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5461), (1, leaf 5453)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5454), (1, leaf 5455), (3, leaf 5456)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5454), (1, leaf 5455), (3, leaf 5456)],
  branch [(0, leaf 5462), (1, leaf 5463)],
  branch [(0, leaf 5457), (1, leaf 5458)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5457), (1, leaf 5458)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5461), (1, leaf 5453)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5454), (1, leaf 5455), (3, leaf 5456)],
  branch [(0, leaf 5464), (1, leaf 5465)],
  branch [(0, leaf 5462), (1, leaf 5463)],
  branch [(0, leaf 5457), (1, leaf 5458)],
  branch [(0, leaf 5459), (1, leaf 5460)],
  branch [(0, leaf 5450), (1, leaf 5451)],
  branch [(0, leaf 5466), (128, leaf 5467), (129, leaf 5468), (131, leaf 5469), (135, leaf 5470)],
  branch [(0, leaf 5409), (1, leaf 5471), (3, leaf 5472)],
  branch [(0, leaf 5473), (1, leaf 5474), (3, leaf 5475), (7, leaf 5476), (15, leaf 5477)],
  branch [(0, leaf 5415), (1, leaf 5478)],
  branch [(0, leaf 5417), (1, leaf 5479)],
  branch [(0, leaf 5480), (1, leaf 5481)],
  branch [(0, leaf 5482), (1, leaf 5483), (3, leaf 5484), (7, leaf 5485), (15, leaf 5486)],
  branch [(0, leaf 5487), (1, leaf 5488), (3, leaf 5489), (7, leaf 5490), (15, leaf 5491)],
  branch [(0, leaf 5492), (1, leaf 5493), (3, leaf 5494), (7, leaf 5495), (15, leaf 5496)],
  branch [(0, leaf 5497), (1, leaf 5479)],
  branch [(0, leaf 5498), (1, leaf 5481)],
  branch [(0, leaf 5473), (1, leaf 5474), (3, leaf 5475), (7, leaf 5499), (15, leaf 5477)],
  branch [(0, leaf 5415), (1, leaf 5500), (3, leaf 5501)],
  branch [(0, leaf 5417), (1, leaf 5502), (3, leaf 5503)],
  branch [(0, leaf 5482), (1, leaf 5483), (3, leaf 5484), (7, leaf 5504), (15, leaf 5486)],
  branch [(0, leaf 5487), (1, leaf 5488), (3, leaf 5489), (7, leaf 5505), (15, leaf 5491)],
  branch [(0, leaf 5492), (1, leaf 5493), (3, leaf 5494), (7, leaf 5506), (15, leaf 5496)],
  branch [(0, leaf 5497), (1, leaf 5479)],
  branch [(0, leaf 5498), (1, leaf 5481)],
  branch [(0, leaf 5507), (1, leaf 5481)],
  branch [(0, leaf 5482), (1, leaf 5483), (3, leaf 5484), (7, leaf 5508), (15, leaf 5486)],
  branch [(0, leaf 5487), (1, leaf 5488), (3, leaf 5489), (7, leaf 5509), (15, leaf 5491)],
  branch [(0, leaf 5497), (1, leaf 5510), (3, leaf 5511), (7, leaf 5512), (15, leaf 5513)],
  branch [(0, leaf 5498), (1, leaf 5514), (3, leaf 5494), (7, leaf 5515), (15, leaf 5496)],
  branch [(0, leaf 5507), (1, leaf 5516), (3, leaf 5517), (7, leaf 5518), (15, leaf 5519)],
  branch [(0, leaf 5425), (1, leaf 5520)],
  branch [(0, leaf 5409), (1, leaf 5471), (3, leaf 5472)],
  branch [(0, leaf 5521), (1, leaf 5522), (3, leaf 5523), (7, leaf 5428), (15, leaf 5477)],
  branch [(0, leaf 5415), (1, leaf 5478)],
  branch [(0, leaf 5417), (1, leaf 5479)],
  branch [(0, leaf 5524), (1, leaf 5481)],
  branch [(0, leaf 5409), (1, leaf 5471), (3, leaf 5472)],
  branch [(0, leaf 5473), (1, leaf 5474), (3, leaf 5475), (7, leaf 5476), (15, leaf 5477)],
  branch [(0, leaf 5415), (1, leaf 5478)],
  branch [(0, leaf 5417), (1, leaf 5479)],
  branch [(0, leaf 5480), (1, leaf 5481)],
  branch [(0, leaf 5525), (1, leaf 5526), (2, leaf 5527), (3, leaf 5528), (5, leaf 5529), (7, leaf 5530),
    (15, leaf 5477)],
  branch [(0, leaf 5415), (1, leaf 5500), (3, leaf 5501)],
  branch [(0, leaf 5417), (1, leaf 5502), (3, leaf 5503)],
  branch [(0, leaf 5409), (1, leaf 5531), (3, leaf 5532)],
  branch [(0, leaf 5482), (1, leaf 5483), (3, leaf 5484), (7, leaf 5533), (15, leaf 5486)],
  branch [(0, leaf 5487), (1, leaf 5488), (3, leaf 5489), (7, leaf 5534), (15, leaf 5491)],
  branch [(0, leaf 5492), (1, leaf 5493), (3, leaf 5494), (7, leaf 5535), (15, leaf 5496)],
  branch [(0, leaf 5497), (1, leaf 5479)],
  branch [(0, leaf 5498), (1, leaf 5481)],
  branch [(0, leaf 5507), (1, leaf 5481)],
  branch [(0, leaf 5432), (1, leaf 5536)],
  branch [(0, leaf 5425), (1, leaf 5520)],
  branch [(0, leaf 5409), (1, leaf 5471), (3, leaf 5472)],
  branch [(0, leaf 5525), (1, leaf 5537), (2, leaf 5527), (3, leaf 5538), (7, leaf 5539), (23, leaf 5540),
    (55, leaf 5541), (119, leaf 5542), (247, branch [(0, leaf 2890), (1, leaf 2891)]), (255, leaf 5477)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1920) (leaf 0))

private theorem checked1920_1924 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1924) :
    checkRoot i = true :=
  checkBlock_sound (start := 1920) (count := 4) rfl i hl hh
private theorem checked1924_1928 (i : Nat) (hl : 1924 ≤ i) (hh : i < 1928) :
    checkRoot i = true :=
  checkBlock_sound (start := 1924) (count := 4) rfl i hl hh
private theorem checked1920_1928 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1928) :
    checkRoot i = true :=
  replay_split checked1920_1924 checked1924_1928 i hl hh
private theorem checked1928_1932 (i : Nat) (hl : 1928 ≤ i) (hh : i < 1932) :
    checkRoot i = true :=
  checkBlock_sound (start := 1928) (count := 4) rfl i hl hh
private theorem checked1932_1936 (i : Nat) (hl : 1932 ≤ i) (hh : i < 1936) :
    checkRoot i = true :=
  checkBlock_sound (start := 1932) (count := 4) rfl i hl hh
private theorem checked1928_1936 (i : Nat) (hl : 1928 ≤ i) (hh : i < 1936) :
    checkRoot i = true :=
  replay_split checked1928_1932 checked1932_1936 i hl hh
private theorem checked1920_1936 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1936) :
    checkRoot i = true :=
  replay_split checked1920_1928 checked1928_1936 i hl hh
private theorem checked1936_1940 (i : Nat) (hl : 1936 ≤ i) (hh : i < 1940) :
    checkRoot i = true :=
  checkBlock_sound (start := 1936) (count := 4) rfl i hl hh
private theorem checked1940_1944 (i : Nat) (hl : 1940 ≤ i) (hh : i < 1944) :
    checkRoot i = true :=
  checkBlock_sound (start := 1940) (count := 4) rfl i hl hh
private theorem checked1936_1944 (i : Nat) (hl : 1936 ≤ i) (hh : i < 1944) :
    checkRoot i = true :=
  replay_split checked1936_1940 checked1940_1944 i hl hh
private theorem checked1944_1948 (i : Nat) (hl : 1944 ≤ i) (hh : i < 1948) :
    checkRoot i = true :=
  checkBlock_sound (start := 1944) (count := 4) rfl i hl hh
private theorem checked1948_1952 (i : Nat) (hl : 1948 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  checkBlock_sound (start := 1948) (count := 4) rfl i hl hh
private theorem checked1944_1952 (i : Nat) (hl : 1944 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  replay_split checked1944_1948 checked1948_1952 i hl hh
private theorem checked1936_1952 (i : Nat) (hl : 1936 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  replay_split checked1936_1944 checked1944_1952 i hl hh
private theorem checked1920_1952 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1952) :
    checkRoot i = true :=
  replay_split checked1920_1936 checked1936_1952 i hl hh
private theorem checked1952_1956 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1956) :
    checkRoot i = true :=
  checkBlock_sound (start := 1952) (count := 4) rfl i hl hh
private theorem checked1956_1960 (i : Nat) (hl : 1956 ≤ i) (hh : i < 1960) :
    checkRoot i = true :=
  checkBlock_sound (start := 1956) (count := 4) rfl i hl hh
private theorem checked1952_1960 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1960) :
    checkRoot i = true :=
  replay_split checked1952_1956 checked1956_1960 i hl hh
private theorem checked1960_1964 (i : Nat) (hl : 1960 ≤ i) (hh : i < 1964) :
    checkRoot i = true :=
  checkBlock_sound (start := 1960) (count := 4) rfl i hl hh
private theorem checked1964_1968 (i : Nat) (hl : 1964 ≤ i) (hh : i < 1968) :
    checkRoot i = true :=
  checkBlock_sound (start := 1964) (count := 4) rfl i hl hh
private theorem checked1960_1968 (i : Nat) (hl : 1960 ≤ i) (hh : i < 1968) :
    checkRoot i = true :=
  replay_split checked1960_1964 checked1964_1968 i hl hh
private theorem checked1952_1968 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1968) :
    checkRoot i = true :=
  replay_split checked1952_1960 checked1960_1968 i hl hh
private theorem checked1968_1972 (i : Nat) (hl : 1968 ≤ i) (hh : i < 1972) :
    checkRoot i = true :=
  checkBlock_sound (start := 1968) (count := 4) rfl i hl hh
private theorem checked1972_1976 (i : Nat) (hl : 1972 ≤ i) (hh : i < 1976) :
    checkRoot i = true :=
  checkBlock_sound (start := 1972) (count := 4) rfl i hl hh
private theorem checked1968_1976 (i : Nat) (hl : 1968 ≤ i) (hh : i < 1976) :
    checkRoot i = true :=
  replay_split checked1968_1972 checked1972_1976 i hl hh
private theorem checked1976_1980 (i : Nat) (hl : 1976 ≤ i) (hh : i < 1980) :
    checkRoot i = true :=
  checkBlock_sound (start := 1976) (count := 4) rfl i hl hh
private theorem checked1980_1984 (i : Nat) (hl : 1980 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  checkBlock_sound (start := 1980) (count := 4) rfl i hl hh
private theorem checked1976_1984 (i : Nat) (hl : 1976 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1976_1980 checked1980_1984 i hl hh
private theorem checked1968_1984 (i : Nat) (hl : 1968 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1968_1976 checked1976_1984 i hl hh
private theorem checked1952_1984 (i : Nat) (hl : 1952 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1952_1968 checked1968_1984 i hl hh
private theorem checked1920_1984 (i : Nat) (hl : 1920 ≤ i) (hh : i < 1984) :
    checkRoot i = true :=
  replay_split checked1920_1952 checked1952_1984 i hl hh
private theorem checked1984_1988 (i : Nat) (hl : 1984 ≤ i) (hh : i < 1988) :
    checkRoot i = true :=
  checkBlock_sound (start := 1984) (count := 4) rfl i hl hh
private theorem checked1988_1992 (i : Nat) (hl : 1988 ≤ i) (hh : i < 1992) :
    checkRoot i = true :=
  checkBlock_sound (start := 1988) (count := 4) rfl i hl hh
private theorem checked1984_1992 (i : Nat) (hl : 1984 ≤ i) (hh : i < 1992) :
    checkRoot i = true :=
  replay_split checked1984_1988 checked1988_1992 i hl hh
private theorem checked1992_1996 (i : Nat) (hl : 1992 ≤ i) (hh : i < 1996) :
    checkRoot i = true :=
  checkBlock_sound (start := 1992) (count := 4) rfl i hl hh
private theorem checked1996_2000 (i : Nat) (hl : 1996 ≤ i) (hh : i < 2000) :
    checkRoot i = true :=
  checkBlock_sound (start := 1996) (count := 4) rfl i hl hh
private theorem checked1992_2000 (i : Nat) (hl : 1992 ≤ i) (hh : i < 2000) :
    checkRoot i = true :=
  replay_split checked1992_1996 checked1996_2000 i hl hh
private theorem checked1984_2000 (i : Nat) (hl : 1984 ≤ i) (hh : i < 2000) :
    checkRoot i = true :=
  replay_split checked1984_1992 checked1992_2000 i hl hh
private theorem checked2000_2004 (i : Nat) (hl : 2000 ≤ i) (hh : i < 2004) :
    checkRoot i = true :=
  checkBlock_sound (start := 2000) (count := 4) rfl i hl hh
private theorem checked2004_2008 (i : Nat) (hl : 2004 ≤ i) (hh : i < 2008) :
    checkRoot i = true :=
  checkBlock_sound (start := 2004) (count := 4) rfl i hl hh
private theorem checked2000_2008 (i : Nat) (hl : 2000 ≤ i) (hh : i < 2008) :
    checkRoot i = true :=
  replay_split checked2000_2004 checked2004_2008 i hl hh
private theorem checked2008_2012 (i : Nat) (hl : 2008 ≤ i) (hh : i < 2012) :
    checkRoot i = true :=
  checkBlock_sound (start := 2008) (count := 4) rfl i hl hh
private theorem checked2012_2016 (i : Nat) (hl : 2012 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  checkBlock_sound (start := 2012) (count := 4) rfl i hl hh
private theorem checked2008_2016 (i : Nat) (hl : 2008 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  replay_split checked2008_2012 checked2012_2016 i hl hh
private theorem checked2000_2016 (i : Nat) (hl : 2000 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  replay_split checked2000_2008 checked2008_2016 i hl hh
private theorem checked1984_2016 (i : Nat) (hl : 1984 ≤ i) (hh : i < 2016) :
    checkRoot i = true :=
  replay_split checked1984_2000 checked2000_2016 i hl hh
private theorem checked2016_2020 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2020) :
    checkRoot i = true :=
  checkBlock_sound (start := 2016) (count := 4) rfl i hl hh
private theorem checked2020_2024 (i : Nat) (hl : 2020 ≤ i) (hh : i < 2024) :
    checkRoot i = true :=
  checkBlock_sound (start := 2020) (count := 4) rfl i hl hh
private theorem checked2016_2024 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2024) :
    checkRoot i = true :=
  replay_split checked2016_2020 checked2020_2024 i hl hh
private theorem checked2024_2028 (i : Nat) (hl : 2024 ≤ i) (hh : i < 2028) :
    checkRoot i = true :=
  checkBlock_sound (start := 2024) (count := 4) rfl i hl hh
private theorem checked2028_2032 (i : Nat) (hl : 2028 ≤ i) (hh : i < 2032) :
    checkRoot i = true :=
  checkBlock_sound (start := 2028) (count := 4) rfl i hl hh
private theorem checked2024_2032 (i : Nat) (hl : 2024 ≤ i) (hh : i < 2032) :
    checkRoot i = true :=
  replay_split checked2024_2028 checked2028_2032 i hl hh
private theorem checked2016_2032 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2032) :
    checkRoot i = true :=
  replay_split checked2016_2024 checked2024_2032 i hl hh
private theorem checked2032_2036 (i : Nat) (hl : 2032 ≤ i) (hh : i < 2036) :
    checkRoot i = true :=
  checkBlock_sound (start := 2032) (count := 4) rfl i hl hh
private theorem checked2036_2040 (i : Nat) (hl : 2036 ≤ i) (hh : i < 2040) :
    checkRoot i = true :=
  checkBlock_sound (start := 2036) (count := 4) rfl i hl hh
private theorem checked2032_2040 (i : Nat) (hl : 2032 ≤ i) (hh : i < 2040) :
    checkRoot i = true :=
  replay_split checked2032_2036 checked2036_2040 i hl hh
private theorem checked2040_2044 (i : Nat) (hl : 2040 ≤ i) (hh : i < 2044) :
    checkRoot i = true :=
  checkBlock_sound (start := 2040) (count := 4) rfl i hl hh
private theorem checked2044_2048 (i : Nat) (hl : 2044 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  checkBlock_sound (start := 2044) (count := 4) rfl i hl hh
private theorem checked2040_2048 (i : Nat) (hl : 2040 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked2040_2044 checked2044_2048 i hl hh
private theorem checked2032_2048 (i : Nat) (hl : 2032 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked2032_2040 checked2040_2048 i hl hh
private theorem checked2016_2048 (i : Nat) (hl : 2016 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked2016_2032 checked2032_2048 i hl hh
private theorem checked1984_2048 (i : Nat) (hl : 1984 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked1984_2016 checked2016_2048 i hl hh
private theorem checked1920_2048 (i : Nat) (hl : 1920 ≤ i) (hh : i < 2048) :
    checkRoot i = true :=
  replay_split checked1920_1984 checked1984_2048 i hl hh

theorem covered (i : Nat) (hl : 1920 ≤ i)
    (hh : i < 2048) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1920_2048 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1920
