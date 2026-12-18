/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/HullOrderType
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Hull order type for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.HullLabels

namespace CompatibleTriangulations

open Set

def ctSameOrderType {I : Type} (p q : I → CTPoint) : Prop :=
  ∀ a b c,
    (0 < ctDet (p a) (p b) (p c) ↔ 0 < ctDet (q a) (q b) (q c)) ∧
    (ctDet (p a) (p b) (p c) < 0 ↔ ctDet (q a) (q b) (q c) < 0)

theorem edgeSupports_iff_of_sameOrderType {I : Type} {p q : I → CTPoint}
    (hs : ctSameOrderType p q) (i j : I) :
    edgeSupports p i j ↔ edgeSupports q i j := by
  unfold edgeSupports
  exact and_congr Iff.rfl (or_congr
    ⟨fun h k hki hkj => (hs i j k).1.mp (h k hki hkj),
     fun h k hki hkj => (hs i j k).1.mpr (h k hki hkj)⟩
    ⟨fun h k hki hkj => (hs i j k).2.mp (h k hki hkj),
     fun h k hki hkj => (hs i j k).2.mpr (h k hki hkj)⟩)

theorem ctBoundary_eq_of_sameOrderType {I : Type} [Fintype I] [Nontrivial I]
    {p q : I → CTPoint} (hp : ctGeneral p) (hq : ctGeneral q)
    (hs : ctSameOrderType p q) :
    ctBoundary p = ctBoundary q := by
  ext i
  rw [boundary_iff_supporting_edge p hp, boundary_iff_supporting_edge q hq]
  exact exists_congr (edgeSupports_iff_of_sameOrderType hs i)

theorem ctBoundary_relabel {I J : Type} (p : I → CTPoint) (f : J ≃ I) :
    ctBoundary (p ∘ f) = f ⁻¹' ctBoundary p := by
  ext i
  change (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ j,
      u * (p (f j)).1 + v * (p (f j)).2 ≤ u * (p (f i)).1 + v * (p (f i)).2) ↔
    (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧ ∀ k,
      u * (p k).1 + v * (p k).2 ≤ u * (p (f i)).1 + v * (p (f i)).2)
  constructor
  · rintro ⟨u, v, huv, h⟩
    refine ⟨u, v, huv, ?_⟩
    intro k
    obtain ⟨j, rfl⟩ := f.surjective k
    exact h j
  · rintro ⟨u, v, huv, h⟩
    exact ⟨u, v, huv, fun j => h (f j)⟩

theorem ctBoundary_ncard_relabel {I J : Type} (p : I → CTPoint) (f : J ≃ I) :
    (ctBoundary (p ∘ f)).ncard = (ctBoundary p).ncard := by
  rw [ctBoundary_relabel, ← Equiv.image_symm_eq_preimage]
  exact ncard_image_of_injective _ f.symm.injective

theorem ctBoundary_ncard_of_sameOrderType {I J : Type} [Fintype I] [Nontrivial I]
    {p : I → CTPoint} {q : J → CTPoint} (f : I ≃ J)
    (hp : ctGeneral p) (hq : ctGeneral (q ∘ f))
    (hs : ctSameOrderType p (q ∘ f)) :
    (ctBoundary p).ncard = (ctBoundary q).ncard :=
  (congrArg ncard (ctBoundary_eq_of_sameOrderType hp hq hs)).trans
    (ctBoundary_ncard_relabel q f)

end CompatibleTriangulations
