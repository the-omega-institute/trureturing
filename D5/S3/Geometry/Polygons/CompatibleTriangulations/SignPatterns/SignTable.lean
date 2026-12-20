/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/SignTable
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Sign table for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SortedReduction

namespace CompatibleTriangulations

open Finset

abbrev TripleCode (n : ℕ) := Fin n → Fin n → Fin n → Bool

def oneSignChange (a b c d : Bool) : Bool :=
  (((a != b).toNat + (b != c).toNat + (c != d).toNat) ≤ 1)

def validSignTable (s : TripleCode n) : Prop :=
  ∀ a b c d, a < b → b < c → c < d → oneSignChange (s a b c) (s a b d) (s a c d) (s b c d)

private theorem oneSignChange_of_real (a b c d : ℝ) (h : ctSignotope a b c d) :
    oneSignChange (decide (0 < a)) (decide (0 < b)) (decide (0 < c)) (decide (0 < d)) := by
  unfold ctSignotope at h
  by_cases ha : 0 < a <;> by_cases hb : 0 < b <;> by_cases hc : 0 < c <;>
    by_cases hd : 0 < d <;> simp [oneSignChange, ha, hb, hc, hd] at h ⊢

noncomputable def coordinatesSignTable {n : ℕ} (p : Fin n → CTPoint) : TripleCode n :=
  fun a b c => decide (0 < ctDet (p a) (p b) (p c))

theorem coordinatesSignTable_valid {n : ℕ} {p : Fin n → CTPoint}
    (hp : ctGeneral p) (hs : StrictMono (fun i => (p i).1)) :
    validSignTable (coordinatesSignTable p) := by
  intro a b c d hab hbc hcd
  apply oneSignChange_of_real
  exact ctSignotope_of_horizontal_order _ _ _ _ (hs hab) (hs hbc) (hs hcd)
    (hp.2 _ _ _ hab.ne (hbc.trans hcd).ne (hab.trans (hbc.trans hcd)).ne.symm)
    (hp.2 _ _ _ (hab.trans hbc).ne hcd.ne (hab.trans (hbc.trans hcd)).ne.symm)

end CompatibleTriangulations
