/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/FlipContact
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Flip contact for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FlipOutsideBase

namespace CompatibleTriangulations

open Set

private theorem ctArea_subset {I : Type} {p : I → CTPoint} {S T : Set I} (h : S ⊆ T) :
    ctArea p S ⊆ ctArea p T := convexHull_mono (image_mono h)

private theorem ctArea_pair_eq {I : Type} (p : I → CTPoint) (a b : I) :
    ctArea p ({a,b} : Set I) = segment ℝ (p a) (p b) := by
  rw [ctArea, image_insert_eq, image_singleton, convexHull_pair]

private theorem vertex_in_pair_subface {I : Type} {p : I → CTPoint}
    (hp : Function.Injective p) {a b : I} (hab : a ≠ b)
    {W : Set I} (hW : W ⊆ {a,b}) (hx : p b ∈ ctArea p W) : b ∈ W := by
  by_contra hb
  have hsingle : W ⊆ {a} := by
    intro i hi
    rcases (show i = a ∨ i = b by simpa only [mem_insert_iff,mem_singleton_iff] using hW hi) with e | e
    · exact e
    · exact (hb (e ▸ hi)).elim
  have hx' := ctArea_subset hsingle hx
  rw [ctArea,image_singleton,convexHull_singleton] at hx'
  exact hab (hp (mem_singleton_iff.mp hx').symm)

private theorem restrict_triangle_pair {I : Type} {U : Set I} {a b c : I} (hc : c ∉ U) :
    ({a,b,c} : Set I) ∩ U ⊆ {a,b} := by
  intro i hi
  rcases (show i = a ∨ i = b ∨ i = c from by
    simpa only [mem_insert_iff,mem_singleton_iff] using hi.1) with rfl | rfl | rfl
  · simp
  · simp
  · exact (hc hi.2).elim

theorem flip_contact_from_one_side {I : Type} {p : I → CTPoint}
    (hp : Function.Injective p) {U : Set I} {a b c d : I}
    (hab : a ≠ b) (hcu : c ∉ U)
    (hcut : ctArea p ({b,c,d} : Set I) ∩ segment ℝ (p a) (p b) = {p b})
    {x : CTPoint} (hnew : x ∈ ctArea p ({b,c,d} : Set I))
    (hold : x ∈ ctArea p (({a,b,c} : Set I) ∩ U)) :
    x ∈ ctArea p (({b,c,d} : Set I) ∩ U) := by
  have hsub := restrict_triangle_pair (a := a) (b := b) hcu
  have hseg : x ∈ segment ℝ (p a) (p b) := by
    rw [← ctArea_pair_eq p a b]
    exact ctArea_subset hsub hold
  have hxmem : x ∈ ctArea p ({b,c,d} : Set I) ∩ segment ℝ (p a) (p b) := ⟨hnew,hseg⟩
  rw [hcut] at hxmem
  have hx := mem_singleton_iff.mp hxmem
  rw [hx] at hold ⊢
  have hbu : b ∈ ({a,b,c} : Set I) ∩ U := vertex_in_pair_subface hp hab hsub hold
  exact subset_convexHull ℝ _ ⟨b, ⟨by simp,hbu.2⟩,rfl⟩

end CompatibleTriangulations
