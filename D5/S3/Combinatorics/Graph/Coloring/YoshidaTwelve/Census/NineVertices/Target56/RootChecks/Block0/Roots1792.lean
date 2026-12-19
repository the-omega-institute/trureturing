/- GID: D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1792
   generality: I
   mirror-B: none(waiver:covered-by-yoshida-threshold-blueprints)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/Upper.prefixes_covered; instance=D5/S3/Combinatorics/Graph/Coloring/YoshidaTwelve/Census/NineVertices/Target56/RootChecks/Block0/Roots1792.covered
   digest: Check the depth-four prefix trees for a block of catalog roots. -/

import D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Patterns

/-! Check the depth-four prefix trees for a block of catalog roots. -/

namespace D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1792

open YoshidaCycleProbe YoshidaEleven

set_option maxRecDepth 16384
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

private def roots : Array (Tree 4) := #[
  branch [(0, leaf 5280), (1, leaf 5281), (3, leaf 5282)],
  branch [(0, leaf 5283), (1, leaf 5284), (3, leaf 5285), (7, leaf 5286), (15, leaf 5287)],
  branch [(0, leaf 5255), (1, leaf 5256), (3, leaf 5257), (7, leaf 5258), (15, leaf 5259)],
  branch [(0, leaf 5260), (1, leaf 5288)],
  branch [(0, leaf 5289), (1, leaf 5267)],
  branch [(0, leaf 5250), (1, leaf 5251), (3, leaf 5252), (7, leaf 5253), (15, leaf 5254)],
  branch [(0, leaf 5283), (1, leaf 5290), (3, leaf 5285), (7, leaf 5286), (15, leaf 5287)],
  branch [(0, leaf 5255), (1, leaf 5256), (3, leaf 5257), (7, leaf 5258), (15, leaf 5259)],
  branch [(0, leaf 5291), (1, leaf 5292)],
  branch [(0, leaf 5268), (1, leaf 5269), (3, leaf 5270)],
  branch [(0, leaf 5293), (1, leaf 5294), (3, leaf 5295), (7, leaf 5296), (15, leaf 5254)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5297), (1, leaf 5267)],
  branch [(0, leaf 5268), (1, leaf 5269), (3, leaf 5270)],
  branch [(0, leaf 5271), (1, leaf 5272), (3, leaf 5273), (7, leaf 5274), (15, leaf 5254)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5277), (1, leaf 5267)],
  branch [(0, leaf 5250), (1, leaf 5251), (3, leaf 5252), (7, leaf 5253), (15, leaf 5254)],
  branch [(0, leaf 5275), (1, leaf 5278), (3, leaf 5279)],
  branch [(0, leaf 5280), (1, leaf 5281), (3, leaf 5282)],
  branch [(0, leaf 5283), (1, leaf 5298), (3, leaf 5285), (7, leaf 5286), (15, leaf 5287)],
  branch [(0, leaf 5255), (1, leaf 5256), (3, leaf 5257), (7, leaf 5258), (15, leaf 5259)],
  branch [(0, leaf 5260), (1, leaf 5288)],
  branch [(0, leaf 5289), (1, leaf 5267)],
  branch [(0, leaf 5299), (1, leaf 5300)],
  branch [(0, leaf 5291), (1, leaf 5292)],
  branch [(0, leaf 5268), (1, leaf 5269), (3, leaf 5270)],
  branch [(0, leaf 5301), (1, leaf 5302), (2, leaf 5303), (3, leaf 5304), (7, leaf 5305), (23, leaf 5306),
    (55, leaf 5307), (119, leaf 5308), (247, branch [(0, leaf 2882), (1, leaf 2883)]), (255, leaf 5254)],
  branch [(0, leaf 5275), (1, leaf 5276)],
  branch [(0, leaf 5281), (2, leaf 5282)],
  branch [(0, leaf 5309), (128, branch [(0, leaf 2884), (1, leaf 2885)]), (129, leaf 5310), (130, leaf
    5311), (131, leaf 5312), (132, leaf 5313), (135, leaf 5314), (136, leaf 5315), (143, leaf 5316), (144,
    leaf 5317), (160, leaf 5318), (192, leaf 5319)],
  branch [(0, leaf 5320), (1, leaf 5321), (3, leaf 5322)],
  branch [(0, leaf 5323), (1, leaf 5324)],
  branch [(0, leaf 5325), (1, leaf 5326), (3, leaf 5327)],
  branch [(0, leaf 5328), (1, leaf 5329), (3, leaf 5330)],
  branch [(0, leaf 5331), (1, leaf 5332), (3, leaf 5333)],
  branch [(0, leaf 5323), (1, leaf 5334), (3, leaf 5335)],
  branch [(0, leaf 5331), (1, leaf 5336)],
  branch [(0, leaf 5323), (1, leaf 5324)],
  branch [(0, leaf 5323), (1, leaf 5324)],
  branch [(0, leaf 5337), (1, leaf 5338), (3, leaf 5339)],
  branch [(0, leaf 5320), (1, leaf 5340)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5342), (1, leaf 5324)],
  branch [(0, leaf 5320), (1, leaf 5321), (3, leaf 5322)],
  branch [(0, leaf 5325), (1, leaf 5326), (3, leaf 5327)],
  branch [(0, leaf 5328), (1, leaf 5343), (3, leaf 5330)],
  branch [(0, leaf 5344), (1, leaf 5345), (3, leaf 5335)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5346), (1, leaf 5324)],
  branch [(0, leaf 5331), (1, leaf 5336)],
  branch [(0, leaf 5347), (1, leaf 5324)],
  branch [(0, leaf 5323), (1, leaf 5324)],
  branch [(0, leaf 5320), (1, leaf 5321), (3, leaf 5322)],
  branch [(0, leaf 5325), (1, leaf 5326), (3, leaf 5327)],
  branch [(0, leaf 5328), (1, leaf 5343), (3, leaf 5330)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5346), (1, leaf 5324)],
  branch [(0, leaf 5331), (1, leaf 5336)],
  branch [(0, leaf 5347), (1, leaf 5324)],
  branch [(0, leaf 5323), (1, leaf 5324)],
  branch [(0, leaf 5331), (1, leaf 5336)],
  branch [(0, leaf 5348), (1, leaf 5349)],
  branch [(0, leaf 5337), (1, leaf 5338), (3, leaf 5339)],
  branch [(0, leaf 5320), (1, leaf 5340)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5350), (1, leaf 5324)],
  branch [(0, leaf 5337), (1, leaf 5338), (3, leaf 5339)],
  branch [(0, leaf 5320), (1, leaf 5340)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5342), (1, leaf 5324)],
  branch [(0, leaf 5320), (1, leaf 5321), (3, leaf 5322)],
  branch [(0, leaf 5325), (1, leaf 5326), (3, leaf 5327)],
  branch [(0, leaf 5328), (1, leaf 5343), (3, leaf 5330)],
  branch [(0, leaf 5344), (1, leaf 5345), (3, leaf 5335)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5346), (1, leaf 5324)],
  branch [(0, leaf 5331), (1, leaf 5336)],
  branch [(0, leaf 5347), (1, leaf 5324)],
  branch [(0, leaf 5323), (1, leaf 5324)],
  branch [(0, leaf 5351), (1, leaf 5352)],
  branch [(0, leaf 5348), (1, leaf 5349)],
  branch [(0, leaf 5337), (1, leaf 5338), (3, leaf 5339)],
  branch [(0, leaf 5320), (1, leaf 5340)],
  branch [(0, leaf 5325), (1, leaf 5341)],
  branch [(0, leaf 5328), (1, leaf 5336)],
  branch [(0, leaf 5345), (2, leaf 5335)],
  branch [(0, leaf 5353), (128, leaf 5354), (129, leaf 5355), (131, leaf 5356), (135, leaf 5357), (143,
    leaf 5358), (159, leaf 5359), (191, leaf 5360), (255, leaf 5361)],
  branch [(0, leaf 5362), (1, leaf 5363), (3, leaf 5364)],
  branch [(0, leaf 5365), (1, leaf 5366), (3, leaf 5367)],
  branch [(0, leaf 5368), (1, leaf 5369)],
  branch [(0, leaf 5370), (1, leaf 5366), (3, leaf 5367)],
  branch [(0, leaf 5368), (1, leaf 5371), (3, leaf 5372)],
  branch [(0, leaf 5368), (1, leaf 5369)],
  branch [(0, leaf 5373), (1, leaf 5374), (3, leaf 5375)],
  branch [(0, leaf 5362), (1, leaf 5376)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5362), (1, leaf 5363), (3, leaf 5364)],
  branch [(0, leaf 5377), (1, leaf 5379), (3, leaf 5380)],
  branch [(0, leaf 5365), (1, leaf 5366), (3, leaf 5367)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5368), (1, leaf 5369)],
  branch [(0, leaf 5362), (1, leaf 5363), (3, leaf 5364)],
  branch [(0, leaf 5377), (1, leaf 5379), (3, leaf 5380)],
  branch [(0, leaf 5365), (1, leaf 5366), (3, leaf 5367)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5368), (1, leaf 5369)],
  branch [(0, leaf 5377), (1, leaf 5379), (3, leaf 5380)],
  branch [(0, leaf 5368), (1, leaf 5369)],
  branch [(0, leaf 5381), (1, leaf 5382)],
  branch [(0, leaf 5373), (1, leaf 5374), (3, leaf 5375)],
  branch [(0, leaf 5362), (1, leaf 5376)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5373), (1, leaf 5374), (3, leaf 5375)],
  branch [(0, leaf 5362), (1, leaf 5376)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5362), (1, leaf 5363), (3, leaf 5364)],
  branch [(0, leaf 5377), (1, leaf 5379), (3, leaf 5380)],
  branch [(0, leaf 5365), (1, leaf 5366), (3, leaf 5367)],
  branch [(0, leaf 5377), (1, leaf 5378)],
  branch [(0, leaf 5368), (1, leaf 5369)],
  branch [(0, leaf 5383), (1, leaf 5240)]
]

private def checkRoot (i : Nat) : Bool :=
  checkTree table 4 8 (catalog8 i) (roots.getD (i - 1792) (leaf 0))

private theorem checked1792_1796 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1796) :
    checkRoot i = true :=
  checkBlock_sound (start := 1792) (count := 4) rfl i hl hh
private theorem checked1796_1800 (i : Nat) (hl : 1796 ≤ i) (hh : i < 1800) :
    checkRoot i = true :=
  checkBlock_sound (start := 1796) (count := 4) rfl i hl hh
private theorem checked1792_1800 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1800) :
    checkRoot i = true :=
  replay_split checked1792_1796 checked1796_1800 i hl hh
private theorem checked1800_1804 (i : Nat) (hl : 1800 ≤ i) (hh : i < 1804) :
    checkRoot i = true :=
  checkBlock_sound (start := 1800) (count := 4) rfl i hl hh
private theorem checked1804_1808 (i : Nat) (hl : 1804 ≤ i) (hh : i < 1808) :
    checkRoot i = true :=
  checkBlock_sound (start := 1804) (count := 4) rfl i hl hh
private theorem checked1800_1808 (i : Nat) (hl : 1800 ≤ i) (hh : i < 1808) :
    checkRoot i = true :=
  replay_split checked1800_1804 checked1804_1808 i hl hh
private theorem checked1792_1808 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1808) :
    checkRoot i = true :=
  replay_split checked1792_1800 checked1800_1808 i hl hh
private theorem checked1808_1812 (i : Nat) (hl : 1808 ≤ i) (hh : i < 1812) :
    checkRoot i = true :=
  checkBlock_sound (start := 1808) (count := 4) rfl i hl hh
private theorem checked1812_1816 (i : Nat) (hl : 1812 ≤ i) (hh : i < 1816) :
    checkRoot i = true :=
  checkBlock_sound (start := 1812) (count := 4) rfl i hl hh
private theorem checked1808_1816 (i : Nat) (hl : 1808 ≤ i) (hh : i < 1816) :
    checkRoot i = true :=
  replay_split checked1808_1812 checked1812_1816 i hl hh
private theorem checked1816_1820 (i : Nat) (hl : 1816 ≤ i) (hh : i < 1820) :
    checkRoot i = true :=
  checkBlock_sound (start := 1816) (count := 4) rfl i hl hh
private theorem checked1820_1824 (i : Nat) (hl : 1820 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  checkBlock_sound (start := 1820) (count := 4) rfl i hl hh
private theorem checked1816_1824 (i : Nat) (hl : 1816 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  replay_split checked1816_1820 checked1820_1824 i hl hh
private theorem checked1808_1824 (i : Nat) (hl : 1808 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  replay_split checked1808_1816 checked1816_1824 i hl hh
private theorem checked1792_1824 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1824) :
    checkRoot i = true :=
  replay_split checked1792_1808 checked1808_1824 i hl hh
private theorem checked1824_1828 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1828) :
    checkRoot i = true :=
  checkBlock_sound (start := 1824) (count := 4) rfl i hl hh
private theorem checked1828_1832 (i : Nat) (hl : 1828 ≤ i) (hh : i < 1832) :
    checkRoot i = true :=
  checkBlock_sound (start := 1828) (count := 4) rfl i hl hh
private theorem checked1824_1832 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1832) :
    checkRoot i = true :=
  replay_split checked1824_1828 checked1828_1832 i hl hh
private theorem checked1832_1836 (i : Nat) (hl : 1832 ≤ i) (hh : i < 1836) :
    checkRoot i = true :=
  checkBlock_sound (start := 1832) (count := 4) rfl i hl hh
private theorem checked1836_1840 (i : Nat) (hl : 1836 ≤ i) (hh : i < 1840) :
    checkRoot i = true :=
  checkBlock_sound (start := 1836) (count := 4) rfl i hl hh
private theorem checked1832_1840 (i : Nat) (hl : 1832 ≤ i) (hh : i < 1840) :
    checkRoot i = true :=
  replay_split checked1832_1836 checked1836_1840 i hl hh
private theorem checked1824_1840 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1840) :
    checkRoot i = true :=
  replay_split checked1824_1832 checked1832_1840 i hl hh
private theorem checked1840_1844 (i : Nat) (hl : 1840 ≤ i) (hh : i < 1844) :
    checkRoot i = true :=
  checkBlock_sound (start := 1840) (count := 4) rfl i hl hh
private theorem checked1844_1848 (i : Nat) (hl : 1844 ≤ i) (hh : i < 1848) :
    checkRoot i = true :=
  checkBlock_sound (start := 1844) (count := 4) rfl i hl hh
private theorem checked1840_1848 (i : Nat) (hl : 1840 ≤ i) (hh : i < 1848) :
    checkRoot i = true :=
  replay_split checked1840_1844 checked1844_1848 i hl hh
private theorem checked1848_1852 (i : Nat) (hl : 1848 ≤ i) (hh : i < 1852) :
    checkRoot i = true :=
  checkBlock_sound (start := 1848) (count := 4) rfl i hl hh
private theorem checked1852_1856 (i : Nat) (hl : 1852 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  checkBlock_sound (start := 1852) (count := 4) rfl i hl hh
private theorem checked1848_1856 (i : Nat) (hl : 1848 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1848_1852 checked1852_1856 i hl hh
private theorem checked1840_1856 (i : Nat) (hl : 1840 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1840_1848 checked1848_1856 i hl hh
private theorem checked1824_1856 (i : Nat) (hl : 1824 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1824_1840 checked1840_1856 i hl hh
private theorem checked1792_1856 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1856) :
    checkRoot i = true :=
  replay_split checked1792_1824 checked1824_1856 i hl hh
private theorem checked1856_1860 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1860) :
    checkRoot i = true :=
  checkBlock_sound (start := 1856) (count := 4) rfl i hl hh
private theorem checked1860_1864 (i : Nat) (hl : 1860 ≤ i) (hh : i < 1864) :
    checkRoot i = true :=
  checkBlock_sound (start := 1860) (count := 4) rfl i hl hh
private theorem checked1856_1864 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1864) :
    checkRoot i = true :=
  replay_split checked1856_1860 checked1860_1864 i hl hh
private theorem checked1864_1868 (i : Nat) (hl : 1864 ≤ i) (hh : i < 1868) :
    checkRoot i = true :=
  checkBlock_sound (start := 1864) (count := 4) rfl i hl hh
private theorem checked1868_1872 (i : Nat) (hl : 1868 ≤ i) (hh : i < 1872) :
    checkRoot i = true :=
  checkBlock_sound (start := 1868) (count := 4) rfl i hl hh
private theorem checked1864_1872 (i : Nat) (hl : 1864 ≤ i) (hh : i < 1872) :
    checkRoot i = true :=
  replay_split checked1864_1868 checked1868_1872 i hl hh
private theorem checked1856_1872 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1872) :
    checkRoot i = true :=
  replay_split checked1856_1864 checked1864_1872 i hl hh
private theorem checked1872_1876 (i : Nat) (hl : 1872 ≤ i) (hh : i < 1876) :
    checkRoot i = true :=
  checkBlock_sound (start := 1872) (count := 4) rfl i hl hh
private theorem checked1876_1880 (i : Nat) (hl : 1876 ≤ i) (hh : i < 1880) :
    checkRoot i = true :=
  checkBlock_sound (start := 1876) (count := 4) rfl i hl hh
private theorem checked1872_1880 (i : Nat) (hl : 1872 ≤ i) (hh : i < 1880) :
    checkRoot i = true :=
  replay_split checked1872_1876 checked1876_1880 i hl hh
private theorem checked1880_1884 (i : Nat) (hl : 1880 ≤ i) (hh : i < 1884) :
    checkRoot i = true :=
  checkBlock_sound (start := 1880) (count := 4) rfl i hl hh
private theorem checked1884_1888 (i : Nat) (hl : 1884 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  checkBlock_sound (start := 1884) (count := 4) rfl i hl hh
private theorem checked1880_1888 (i : Nat) (hl : 1880 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  replay_split checked1880_1884 checked1884_1888 i hl hh
private theorem checked1872_1888 (i : Nat) (hl : 1872 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  replay_split checked1872_1880 checked1880_1888 i hl hh
private theorem checked1856_1888 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1888) :
    checkRoot i = true :=
  replay_split checked1856_1872 checked1872_1888 i hl hh
private theorem checked1888_1892 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1892) :
    checkRoot i = true :=
  checkBlock_sound (start := 1888) (count := 4) rfl i hl hh
private theorem checked1892_1896 (i : Nat) (hl : 1892 ≤ i) (hh : i < 1896) :
    checkRoot i = true :=
  checkBlock_sound (start := 1892) (count := 4) rfl i hl hh
private theorem checked1888_1896 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1896) :
    checkRoot i = true :=
  replay_split checked1888_1892 checked1892_1896 i hl hh
private theorem checked1896_1900 (i : Nat) (hl : 1896 ≤ i) (hh : i < 1900) :
    checkRoot i = true :=
  checkBlock_sound (start := 1896) (count := 4) rfl i hl hh
private theorem checked1900_1904 (i : Nat) (hl : 1900 ≤ i) (hh : i < 1904) :
    checkRoot i = true :=
  checkBlock_sound (start := 1900) (count := 4) rfl i hl hh
private theorem checked1896_1904 (i : Nat) (hl : 1896 ≤ i) (hh : i < 1904) :
    checkRoot i = true :=
  replay_split checked1896_1900 checked1900_1904 i hl hh
private theorem checked1888_1904 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1904) :
    checkRoot i = true :=
  replay_split checked1888_1896 checked1896_1904 i hl hh
private theorem checked1904_1908 (i : Nat) (hl : 1904 ≤ i) (hh : i < 1908) :
    checkRoot i = true :=
  checkBlock_sound (start := 1904) (count := 4) rfl i hl hh
private theorem checked1908_1912 (i : Nat) (hl : 1908 ≤ i) (hh : i < 1912) :
    checkRoot i = true :=
  checkBlock_sound (start := 1908) (count := 4) rfl i hl hh
private theorem checked1904_1912 (i : Nat) (hl : 1904 ≤ i) (hh : i < 1912) :
    checkRoot i = true :=
  replay_split checked1904_1908 checked1908_1912 i hl hh
private theorem checked1912_1916 (i : Nat) (hl : 1912 ≤ i) (hh : i < 1916) :
    checkRoot i = true :=
  checkBlock_sound (start := 1912) (count := 4) rfl i hl hh
private theorem checked1916_1920 (i : Nat) (hl : 1916 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  checkBlock_sound (start := 1916) (count := 4) rfl i hl hh
private theorem checked1912_1920 (i : Nat) (hl : 1912 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1912_1916 checked1916_1920 i hl hh
private theorem checked1904_1920 (i : Nat) (hl : 1904 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1904_1912 checked1912_1920 i hl hh
private theorem checked1888_1920 (i : Nat) (hl : 1888 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1888_1904 checked1904_1920 i hl hh
private theorem checked1856_1920 (i : Nat) (hl : 1856 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1856_1888 checked1888_1920 i hl hh
private theorem checked1792_1920 (i : Nat) (hl : 1792 ≤ i) (hh : i < 1920) :
    checkRoot i = true :=
  replay_split checked1792_1856 checked1856_1920 i hl hh

theorem covered (i : Nat) (hl : 1792 ≤ i)
    (hh : i < 1920) : AllExtensions (HasWitness edges) 8 (catalog8 i) 4 :=
  checkTree_sound edges_ne patterns_checked (YoshidaTen.catalog_bound i) (checked1792_1920 i hl hh)

end D5.S3.Combinatorics.Graph.Coloring.YoshidaTwelve.Census.NineVertices.Target56.Roots1792
