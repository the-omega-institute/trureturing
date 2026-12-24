/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PackedSigns
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Packed signs for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PackedCensus
import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshReflection

namespace CompatibleTriangulations

namespace PackedSignSearch

def orderedSign {n : Nat} (mask : Nat) (a b c : Fin n) : Bool :=
  if a < b then
    if b < c then mask.testBit (bitIndex a b c)
    else if a < c then !(mask.testBit (bitIndex a c b))
    else mask.testBit (bitIndex c a b)
  else
    if a < c then !(mask.testBit (bitIndex b a c))
    else if b < c then mask.testBit (bitIndex b c a)
    else !(mask.testBit (bitIndex c b a))

private theorem determinant_swap_first (a b c : CTPoint) : ctDet b a c = -ctDet a b c := by
  unfold ctDet
  ring

private theorem determinant_swap_last (a b c : CTPoint) : ctDet a c b = -ctDet a b c := by
  unfold ctDet
  ring

private theorem flipped_sign {x : ℝ} (hx : x ≠ 0) : (!decide (0 < x)) = decide (0 < -x) := by
  rcases lt_or_gt_of_ne hx with h | h
  · have hno := not_lt_of_ge h.le
    simp [h,hno]
  · have hno := not_lt_of_ge h.le
    simp [h,hno]

theorem orderedSign_matches {n : Nat} {p : Fin n → CTPoint} (hp : ctGeneral p)
    {mask : Nat} (hm : ∀ a b c, a < b → b < c →
      mask.testBit (bitIndex a b c) = coordinatesSignTable p a b c) :
    FiniteMeshChecks.Matches p (orderedSign mask) := by
  intro a b c hab hbc hca
  have hNE (i j k : Fin n) (hij : i < j) (hjk : j < k) :
      ctDet (p i) (p j) (p k) ≠ 0 :=
    hp.2 i j k hij.ne hjk.ne (hij.trans hjk).ne.symm
  have nonzero {i j k : Fin n} (hij : i < j) (hjk : j < k) :
      (!coordinatesSignTable p i j k) = decide (0 < -ctDet (p i) (p j) (p k)) :=
    flipped_sign (hNE i j k hij hjk)
  have cycle (i j k : Fin n) :
      ctDet (p k) (p i) (p j) = ctDet (p i) (p j) (p k) :=
    (ctDet_pos_cyclic (p j) (p k) (p i)).trans (ctDet_pos_cyclic (p i) (p j) (p k))
  rcases lt_or_gt_of_ne hab with h | h
  · by_cases h' : b < c
    · simp only [orderedSign,h,ite_true,h',hm a b c h h',coordinatesSignTable,decide_eq_true_eq]
    · have hcb := lt_of_le_of_ne (le_of_not_gt h') hbc.symm
      by_cases h'' : a < c
      · simp only [orderedSign,h,ite_true,h',ite_false,h'',hm a c b h'' hcb,
          nonzero h'' hcb,decide_eq_true_eq,determinant_swap_last (p a) (p c) (p b)]
      · have hca' := lt_of_le_of_ne (le_of_not_gt h'') hca
        simp only [orderedSign,h,ite_true,h',ite_false,h'',hm c a b hca' h,
          coordinatesSignTable,decide_eq_true_eq,ctDet_pos_cyclic (p c) (p a) (p b)]
  · have hno := not_lt_of_ge h.le
    by_cases h' : a < c
    · simp only [orderedSign,hno,ite_false,h',ite_true,hm b a c h h',nonzero h h',
        decide_eq_true_eq,determinant_swap_first (p b) (p a) (p c)]
    · have hca' := lt_of_le_of_ne (le_of_not_gt h') hca
      by_cases h'' : b < c
      · simp only [orderedSign,hno,h',ite_false,h'',ite_true,hm b c a h'' hca',
          coordinatesSignTable,decide_eq_true_eq,cycle b c a]
      · have hcb := lt_of_le_of_ne (le_of_not_gt h'') hbc.symm
        have hdet : ctDet (p a) (p b) (p c) = -ctDet (p c) (p b) (p a) := by
          rw [determinant_swap_first (p b) (p a) (p c),ctDet_pos_cyclic (p c) (p b) (p a)]
        simp only [orderedSign,hno,h',ite_false,h'',hm c b a hcb h,nonzero hcb h,
          decide_eq_true_eq,hdet]

end PackedSignSearch

end CompatibleTriangulations
