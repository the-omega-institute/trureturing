/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPairCoverage
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Pairs/EightPairCoverage.eight_pairs
   digest: Lift the finite incidence check to all pairs of eight-point representatives. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Meshes.Family8All
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PairCoverage
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock000
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock001
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock002
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock003
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock004
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock005
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock006
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock007
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock008
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock009
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock010
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock011
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock012
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock013
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock014
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock015
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock016
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Certificates.Pairs.EightPatternsBlock017

namespace CompatibleTriangulations

open PackedSignSearch

set_option maxRecDepth 4096 in
theorem eight_pairs : checkPairs allRows8 = true := by
  refine checkPairs_of_patterns (candidates := list8Patterns) ?_ list8Patterns_ok
  unfold allRows8 family8Blocks
  have evidence :
      (
        ([Family8Block000.rows, Family8Block001.rows, Family8Block002.rows, Family8Block003.rows, Family8Block004.rows, Family8Block005.rows, Family8Block006.rows, Family8Block007.rows, Family8Block008.rows, Family8Block009.rows, Family8Block010.rows, Family8Block011.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block012.rows, Family8Block013.rows, Family8Block014.rows, Family8Block015.rows, Family8Block016.rows, Family8Block017.rows, Family8Block018.rows, Family8Block019.rows, Family8Block020.rows, Family8Block021.rows, Family8Block022.rows, Family8Block023.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block024.rows, Family8Block025.rows, Family8Block026.rows, Family8Block027.rows, Family8Block028.rows, Family8Block029.rows, Family8Block030.rows, Family8Block031.rows, Family8Block032.rows, Family8Block033.rows, Family8Block034.rows, Family8Block035.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block036.rows, Family8Block037.rows, Family8Block038.rows, Family8Block039.rows, Family8Block040.rows, Family8Block041.rows, Family8Block042.rows, Family8Block043.rows, Family8Block044.rows, Family8Block045.rows, Family8Block046.rows, Family8Block047.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block048.rows, Family8Block049.rows, Family8Block050.rows, Family8Block051.rows, Family8Block052.rows, Family8Block053.rows, Family8Block054.rows, Family8Block055.rows, Family8Block056.rows, Family8Block057.rows, Family8Block058.rows, Family8Block059.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block060.rows, Family8Block061.rows, Family8Block062.rows, Family8Block063.rows, Family8Block064.rows, Family8Block065.rows, Family8Block066.rows, Family8Block067.rows, Family8Block068.rows, Family8Block069.rows, Family8Block070.rows, Family8Block071.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block072.rows, Family8Block073.rows, Family8Block074.rows, Family8Block075.rows, Family8Block076.rows, Family8Block077.rows, Family8Block078.rows, Family8Block079.rows, Family8Block080.rows, Family8Block081.rows, Family8Block082.rows, Family8Block083.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block084.rows, Family8Block085.rows, Family8Block086.rows, Family8Block087.rows, Family8Block088.rows, Family8Block089.rows, Family8Block090.rows, Family8Block091.rows, Family8Block092.rows, Family8Block093.rows, Family8Block094.rows, Family8Block095.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block096.rows, Family8Block097.rows, Family8Block098.rows, Family8Block099.rows, Family8Block100.rows, Family8Block101.rows, Family8Block102.rows, Family8Block103.rows, Family8Block104.rows, Family8Block105.rows, Family8Block106.rows, Family8Block107.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block108.rows, Family8Block109.rows, Family8Block110.rows, Family8Block111.rows, Family8Block112.rows, Family8Block113.rows, Family8Block114.rows, Family8Block115.rows, Family8Block116.rows, Family8Block117.rows, Family8Block118.rows, Family8Block119.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block120.rows, Family8Block121.rows, Family8Block122.rows, Family8Block123.rows, Family8Block124.rows, Family8Block125.rows, Family8Block126.rows, Family8Block127.rows, Family8Block128.rows, Family8Block129.rows, Family8Block130.rows, Family8Block131.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block132.rows, Family8Block133.rows, Family8Block134.rows, Family8Block135.rows, Family8Block136.rows, Family8Block137.rows, Family8Block138.rows, Family8Block139.rows, Family8Block140.rows, Family8Block141.rows, Family8Block142.rows, Family8Block143.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block144.rows, Family8Block145.rows, Family8Block146.rows, Family8Block147.rows, Family8Block148.rows, Family8Block149.rows, Family8Block150.rows, Family8Block151.rows, Family8Block152.rows, Family8Block153.rows, Family8Block154.rows, Family8Block155.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block156.rows, Family8Block157.rows, Family8Block158.rows, Family8Block159.rows, Family8Block160.rows, Family8Block161.rows, Family8Block162.rows, Family8Block163.rows, Family8Block164.rows, Family8Block165.rows, Family8Block166.rows, Family8Block167.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block168.rows, Family8Block169.rows, Family8Block170.rows, Family8Block171.rows, Family8Block172.rows, Family8Block173.rows, Family8Block174.rows, Family8Block175.rows, Family8Block176.rows, Family8Block177.rows, Family8Block178.rows, Family8Block179.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block180.rows, Family8Block181.rows, Family8Block182.rows, Family8Block183.rows, Family8Block184.rows, Family8Block185.rows, Family8Block186.rows, Family8Block187.rows, Family8Block188.rows, Family8Block189.rows, Family8Block190.rows, Family8Block191.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block192.rows, Family8Block193.rows, Family8Block194.rows, Family8Block195.rows, Family8Block196.rows, Family8Block197.rows, Family8Block198.rows, Family8Block199.rows, Family8Block200.rows, Family8Block201.rows, Family8Block202.rows, Family8Block203.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row))) &&
        ([Family8Block204.rows, Family8Block205.rows, Family8Block206.rows, Family8Block207.rows].flatten.all
          (fun row => list8Patterns.contains (pattern row)))) = true := by
    simp only [EightPatternsBlock000.covers, EightPatternsBlock001.covers, EightPatternsBlock002.covers, EightPatternsBlock003.covers, EightPatternsBlock004.covers, EightPatternsBlock005.covers, EightPatternsBlock006.covers, EightPatternsBlock007.covers, EightPatternsBlock008.covers, EightPatternsBlock009.covers, EightPatternsBlock010.covers, EightPatternsBlock011.covers, EightPatternsBlock012.covers, EightPatternsBlock013.covers, EightPatternsBlock014.covers, EightPatternsBlock015.covers, EightPatternsBlock016.covers, EightPatternsBlock017.covers, Bool.and_self]
  simpa only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil,
    Bool.and_true, Bool.and_assoc] using evidence

end CompatibleTriangulations
