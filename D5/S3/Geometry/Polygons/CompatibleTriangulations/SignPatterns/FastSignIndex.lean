/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/FastSignIndex
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/GeometryFromTree.geometry_of_tree_orbits; premises=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/FastSignIndex.fastIndex_eq
   digest: Fast sign index for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PackedSigns

namespace CompatibleTriangulations

namespace PackedSignSearch

def fastIndex (a b c : Nat) : Nat :=
  c * (c - 1) * (c - 2) / 6 + a * (2*c - a - 1) / 2 + (b-a-1)

def signsAt {n : Nat} (mask : Nat) (a b c : Fin n) : Bool :=
  if a < b then
    if b < c then mask.testBit (fastIndex a b c)
    else if a < c then !(mask.testBit (fastIndex a c b))
    else mask.testBit (fastIndex c a b)
  else
    if a < c then !(mask.testBit (fastIndex b a c))
    else if b < c then mask.testBit (fastIndex b c a)
    else !(mask.testBit (fastIndex c b a))

theorem signsAt_eq {n : Nat}
    (h : ∀ a b c : Fin n, a < b → b < c → fastIndex a b c = bitIndex a b c)
    (mask : Nat) (a b c : Fin n) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    signsAt mask a b c = orderedSign mask a b c := by
  by_cases hab' : a < b
  · by_cases hbc' : b < c
    · simp [signsAt,orderedSign,hab',hbc',h _ _ _ hab' hbc']
    · have hcb := lt_of_le_of_ne (le_of_not_gt hbc') hbc.symm
      by_cases hac : a < c
      · simp [signsAt,orderedSign,hab',hbc',hac,h _ _ _ hac hcb]
      · have hca' := lt_of_le_of_ne (le_of_not_gt hac) hca
        simp [signsAt,orderedSign,hab',hbc',hac,h _ _ _ hca' hab']
  · have hba := lt_of_le_of_ne (le_of_not_gt hab') hab.symm
    by_cases hac : a < c
    · simp [signsAt,orderedSign,hab',hac,h _ _ _ hba hac]
    · by_cases hbc' : b < c
      · have hca' := lt_of_le_of_ne (le_of_not_gt hac) hca
        simp [signsAt,orderedSign,hab',hac,hbc',h _ _ _ hbc' hca']
      · have hcb := lt_of_le_of_ne (le_of_not_gt hbc') hbc.symm
        simp [signsAt,orderedSign,hab',hac,hbc',h _ _ _ hcb hba]

theorem fastIndex_eq {n : Nat} (hn : 3 ≤ n) (h8 : n ≤ 8) :
    ∀ a b c : Fin n, a < b → b < c → fastIndex a b c = bitIndex a b c := by
  have v : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases v with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end PackedSignSearch

end CompatibleTriangulations
