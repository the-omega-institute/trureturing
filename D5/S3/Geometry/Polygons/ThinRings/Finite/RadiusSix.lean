/- GID: D5/S3/Geometry/Polygons/ThinRings/Finite/RadiusSix
   generality: G
   mirror-B: D5/B/S3/Geometry/Polygons/ThinRings/Finite/RadiusSix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/ThinRings/SmallRadii.small_radius_lower; instance=D5/S3/Geometry/Polygons/ThinRings/Finite/Certificate.six_bases_for_lattice_hull
   digest: Kernel replay of the neighborhood inequalities at radius six. -/

module

import all D5.S3.Geometry.Polygons.ThinRings.Finite.RowChecker
import all D5.S3.Geometry.Polygons.ThinRings.Finite.RadiusSixRows

/-! Kernel replay of the neighborhood inequalities at radius six. -/

namespace MehrdadSixBases

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private theorem count6_covered_0 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 0 2 := by
  have h : checkCounts 6 192 rows6 0 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_2 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 2 4 := by
  have h : checkCounts 6 192 rows6 2 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_4 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 4 6 := by
  have h : checkCounts 6 192 rows6 4 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_6 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 6 8 := by
  have h : checkCounts 6 192 rows6 6 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_8 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 8 10 := by
  have h : checkCounts 6 192 rows6 8 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_10 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 10 12 := by
  have h : checkCounts 6 192 rows6 10 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_12 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 12 14 := by
  have h : checkCounts 6 192 rows6 12 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_14 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 14 16 := by
  have h : checkCounts 6 192 rows6 14 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_16 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 16 18 := by
  have h : checkCounts 6 192 rows6 16 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_18 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 18 20 := by
  have h : checkCounts 6 192 rows6 18 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_20 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 20 22 := by
  have h : checkCounts 6 192 rows6 20 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_22 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 22 24 := by
  have h : checkCounts 6 192 rows6 22 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_24 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 24 26 := by
  have h : checkCounts 6 192 rows6 24 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_26 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 26 28 := by
  have h : checkCounts 6 192 rows6 26 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_28 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 28 30 := by
  have h : checkCounts 6 192 rows6 28 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_30 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 30 32 := by
  have h : checkCounts 6 192 rows6 30 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_32 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 32 34 := by
  have h : checkCounts 6 192 rows6 32 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_34 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 34 36 := by
  have h : checkCounts 6 192 rows6 34 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_36 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 36 38 := by
  have h : checkCounts 6 192 rows6 36 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_38 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 38 40 := by
  have h : checkCounts 6 192 rows6 38 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_40 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 40 42 := by
  have h : checkCounts 6 192 rows6 40 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_42 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 42 44 := by
  have h : checkCounts 6 192 rows6 42 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_44 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 44 46 := by
  have h : checkCounts 6 192 rows6 44 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_46 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 46 48 := by
  have h : checkCounts 6 192 rows6 46 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_48 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 48 50 := by
  have h : checkCounts 6 192 rows6 48 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_50 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 50 52 := by
  have h : checkCounts 6 192 rows6 50 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_52 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 52 54 := by
  have h : checkCounts 6 192 rows6 52 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_54 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 54 56 := by
  have h : checkCounts 6 192 rows6 54 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_56 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 56 58 := by
  have h : checkCounts 6 192 rows6 56 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_58 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 58 60 := by
  have h : checkCounts 6 192 rows6 58 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_60 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 60 62 := by
  have h : checkCounts 6 192 rows6 60 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_62 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 62 64 := by
  have h : checkCounts 6 192 rows6 62 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_64 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 64 66 := by
  have h : checkCounts 6 192 rows6 64 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_66 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 66 68 := by
  have h : checkCounts 6 192 rows6 66 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_68 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 68 70 := by
  have h : checkCounts 6 192 rows6 68 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_70 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 70 72 := by
  have h : checkCounts 6 192 rows6 70 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_72 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 72 74 := by
  have h : checkCounts 6 192 rows6 72 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_74 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 74 76 := by
  have h : checkCounts 6 192 rows6 74 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_76 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 76 78 := by
  have h : checkCounts 6 192 rows6 76 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_78 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 78 80 := by
  have h : checkCounts 6 192 rows6 78 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_80 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 80 82 := by
  have h : checkCounts 6 192 rows6 80 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_82 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 82 84 := by
  have h : checkCounts 6 192 rows6 82 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_84 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 84 86 := by
  have h : checkCounts 6 192 rows6 84 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_86 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 86 88 := by
  have h : checkCounts 6 192 rows6 86 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_88 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 88 90 := by
  have h : checkCounts 6 192 rows6 88 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_90 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 90 92 := by
  have h : checkCounts 6 192 rows6 90 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_92 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 92 94 := by
  have h : checkCounts 6 192 rows6 92 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_94 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 94 96 := by
  have h : checkCounts 6 192 rows6 94 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_96 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 96 98 := by
  have h : checkCounts 6 192 rows6 96 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_98 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 98 100 := by
  have h : checkCounts 6 192 rows6 98 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_100 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 100 102 := by
  have h : checkCounts 6 192 rows6 100 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_102 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 102 104 := by
  have h : checkCounts 6 192 rows6 102 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_104 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 104 106 := by
  have h : checkCounts 6 192 rows6 104 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_106 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 106 108 := by
  have h : checkCounts 6 192 rows6 106 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_108 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 108 110 := by
  have h : checkCounts 6 192 rows6 108 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_110 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 110 112 := by
  have h : checkCounts 6 192 rows6 110 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_112 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 112 114 := by
  have h : checkCounts 6 192 rows6 112 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_114 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 114 116 := by
  have h : checkCounts 6 192 rows6 114 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_116 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 116 118 := by
  have h : checkCounts 6 192 rows6 116 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_118 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 118 120 := by
  have h : checkCounts 6 192 rows6 118 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_120 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 120 122 := by
  have h : checkCounts 6 192 rows6 120 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_122 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 122 124 := by
  have h : checkCounts 6 192 rows6 122 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_124 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 124 126 := by
  have h : checkCounts 6 192 rows6 124 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_126 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 126 128 := by
  have h : checkCounts 6 192 rows6 126 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_128 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 128 130 := by
  have h : checkCounts 6 192 rows6 128 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_130 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 130 132 := by
  have h : checkCounts 6 192 rows6 130 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_132 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 132 134 := by
  have h : checkCounts 6 192 rows6 132 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_134 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 134 136 := by
  have h : checkCounts 6 192 rows6 134 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_136 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 136 138 := by
  have h : checkCounts 6 192 rows6 136 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_138 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 138 140 := by
  have h : checkCounts 6 192 rows6 138 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_140 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 140 142 := by
  have h : checkCounts 6 192 rows6 140 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_142 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 142 144 := by
  have h : checkCounts 6 192 rows6 142 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_144 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 144 146 := by
  have h : checkCounts 6 192 rows6 144 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_146 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 146 148 := by
  have h : checkCounts 6 192 rows6 146 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_148 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 148 150 := by
  have h : checkCounts 6 192 rows6 148 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_150 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 150 152 := by
  have h : checkCounts 6 192 rows6 150 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_152 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 152 154 := by
  have h : checkCounts 6 192 rows6 152 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_154 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 154 156 := by
  have h : checkCounts 6 192 rows6 154 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_156 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 156 158 := by
  have h : checkCounts 6 192 rows6 156 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_158 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 158 160 := by
  have h : checkCounts 6 192 rows6 158 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_160 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 160 162 := by
  have h : checkCounts 6 192 rows6 160 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_162 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 162 164 := by
  have h : checkCounts 6 192 rows6 162 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_164 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 164 166 := by
  have h : checkCounts 6 192 rows6 164 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_166 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 166 168 := by
  have h : checkCounts 6 192 rows6 166 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_168 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 168 170 := by
  have h : checkCounts 6 192 rows6 168 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_170 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 170 172 := by
  have h : checkCounts 6 192 rows6 170 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_172 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 172 174 := by
  have h : checkCounts 6 192 rows6 172 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_174 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 174 176 := by
  have h : checkCounts 6 192 rows6 174 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_176 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 176 178 := by
  have h : checkCounts 6 192 rows6 176 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_178 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 178 180 := by
  have h : checkCounts 6 192 rows6 178 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_180 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 180 182 := by
  have h : checkCounts 6 192 rows6 180 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_182 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 182 184 := by
  have h : checkCounts 6 192 rows6 182 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_184 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 184 186 := by
  have h : checkCounts 6 192 rows6 184 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_186 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 186 188 := by
  have h : checkCounts 6 192 rows6 186 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_188 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 188 190 := by
  have h : checkCounts 6 192 rows6 188 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_190 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 190 192 := by
  have h : checkCounts 6 192 rows6 190 2 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr
private theorem count6_covered_192 :
    OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 192 193 := by
  have h : checkCounts 6 192 rows6 192 1 = true := by
    decide +kernel
  exact fun _ hl hr => checkCounts_at h hl hr

private theorem count6_covered : OnRows (fun j => checkRow 6 (tableRow 192 rows6) j = true) 0 193 :=
  (cover (cover (cover (cover (cover (cover count6_covered_0
              (cover count6_covered_2
                count6_covered_4))
            (cover count6_covered_6
              (cover count6_covered_8
                count6_covered_10)))
          (cover (cover count6_covered_12
              (cover count6_covered_14
                count6_covered_16))
            (cover count6_covered_18
              (cover count6_covered_20
                count6_covered_22))))
        (cover (cover (cover count6_covered_24
              (cover count6_covered_26
                count6_covered_28))
            (cover count6_covered_30
              (cover count6_covered_32
                count6_covered_34)))
          (cover (cover count6_covered_36
              (cover count6_covered_38
                count6_covered_40))
            (cover count6_covered_42
              (cover count6_covered_44
                count6_covered_46)))))
      (cover (cover (cover (cover count6_covered_48
              (cover count6_covered_50
                count6_covered_52))
            (cover count6_covered_54
              (cover count6_covered_56
                count6_covered_58)))
          (cover (cover count6_covered_60
              (cover count6_covered_62
                count6_covered_64))
            (cover count6_covered_66
              (cover count6_covered_68
                count6_covered_70))))
        (cover (cover (cover count6_covered_72
              (cover count6_covered_74
                count6_covered_76))
            (cover count6_covered_78
              (cover count6_covered_80
                count6_covered_82)))
          (cover (cover count6_covered_84
              (cover count6_covered_86
                count6_covered_88))
            (cover count6_covered_90
              (cover count6_covered_92
                count6_covered_94))))))
    (cover (cover (cover (cover (cover count6_covered_96
              (cover count6_covered_98
                count6_covered_100))
            (cover count6_covered_102
              (cover count6_covered_104
                count6_covered_106)))
          (cover (cover count6_covered_108
              (cover count6_covered_110
                count6_covered_112))
            (cover count6_covered_114
              (cover count6_covered_116
                count6_covered_118))))
        (cover (cover (cover count6_covered_120
              (cover count6_covered_122
                count6_covered_124))
            (cover count6_covered_126
              (cover count6_covered_128
                count6_covered_130)))
          (cover (cover count6_covered_132
              (cover count6_covered_134
                count6_covered_136))
            (cover count6_covered_138
              (cover count6_covered_140
                count6_covered_142)))))
      (cover (cover (cover (cover count6_covered_144
              (cover count6_covered_146
                count6_covered_148))
            (cover count6_covered_150
              (cover count6_covered_152
                count6_covered_154)))
          (cover (cover count6_covered_156
              (cover count6_covered_158
                count6_covered_160))
            (cover count6_covered_162
              (cover count6_covered_164
                count6_covered_166))))
        (cover (cover (cover count6_covered_168
              (cover count6_covered_170
                count6_covered_172))
            (cover count6_covered_174
              (cover count6_covered_176
                count6_covered_178)))
          (cover (cover count6_covered_180
              (cover count6_covered_182
                count6_covered_184))
            (cover (cover count6_covered_186
                count6_covered_188)
              (cover count6_covered_190
                count6_covered_192)))))))

theorem base6 : BaseBound 6 192 :=
  baseBound_of_table (table := rows6)
    (fun j hj => rows6_covered j (by omega) (by omega))
    (fun j hj => count6_covered j (by omega) (by omega))

end MehrdadSixBases
