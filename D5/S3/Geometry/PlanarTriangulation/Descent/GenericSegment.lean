/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/GenericSegment
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal generic segment lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.MeshHeight
import D5.S3.Geometry.PlanarTriangulation.Flip.HullInterior

namespace D5.S3.Geometry.PlanarTriangulation

open Set

theorem planar_pair_span_empty_interior (a b : Point) :
    interior (affineSpan ℝ ({a,b} : Set Point) : Set Point) = ∅ := by
  by_contra h
  have ht₀ := isOpen_interior.affineSpan_eq_top (nonempty_iff_ne_empty.mpr h)
  have ht : affineSpan ℝ ({a,b} : Set Point) = ⊤ := by
    have hm := affineSpan_mono (k := ℝ) (interior_subset :
      interior (affineSpan ℝ ({a,b} : Set Point) : Set Point) ⊆
        (affineSpan ℝ ({a,b} : Set Point) : Set Point))
    rw [ht₀, AffineSubspace.affineSpan_coe] at hm
    exact top_unique hm
  have hcard : ({a,b} : Set Point).encard ≤ 2 := by
    simpa [one_add_one_eq_two] using Set.encard_insert_le ({b} : Set Point) a
  have hfin : ({a,b} : Set Point).Finite := (finite_singleton b).insert a
  have hdim : ({a,b} : Set Point).encard ≤ Module.finrank ℝ Point := by
    simpa [Point,Module.finrank_fintype_fun_eq_card] using hcard
  exact affineSpan_image_ne_top_of_encard_le_finrank ℝ hfin hdim id (by simpa using ht)

/-- A line from a generic interior point to a fixed vertex misses all
    vertices up to, and excluding, its endpoint. -/
theorem exists_segment_avoiding_vertices {P : Set Point}
    (hP : P.Finite) {A : Set Point} (hgoal : (interior A).Nonempty) (y : Point) :
    ∃ x ∈ interior A, x ≠ y ∧ ∀ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap x y t ∉ P := by
  classical
  let _ := hP.to_subtype
  let bad (v : P) := (affineSpan ℝ ({y,v.val} : Set Point) : Set Point)
  have hb (v : P) : IsClosed (bad v) := AffineSubspace.closed_of_finiteDimensional _
  have hnd (v : P) : IsNowhereDense (bad v) :=
    (hb v).isNowhereDense_iff.mpr (planar_pair_span_empty_interior y v.val)
  have hsnd : IsNowhereDense ({y} : Set Point) := by
    have hn := (AffineSubspace.closed_of_finiteDimensional
      (affineSpan ℝ ({y,y} : Set Point))).isNowhereDense_iff.mpr
        (planar_pair_span_empty_interior y y)
    exact hn.mono (by simp)
  have hbadc : IsClosed (({y} : Set Point) ∪ ⋃ v, bad v) :=
    isClosed_singleton.union (isClosed_iUnion_of_finite hb)
  have hbadn : IsNowhereDense (({y} : Set Point) ∪ ⋃ v, bad v) :=
    hsnd.union (IsNowhereDense.iUnion hnd)
  have hd := (isClosed_isNowhereDense_iff_compl.mp ⟨hbadc,hbadn⟩).2
  obtain ⟨x,hx,hclean⟩ := hd.inter_open_nonempty _ isOpen_interior hgoal
  have hxy : x ≠ y := fun h => hclean (Or.inl h)
  refine ⟨x,hx,hxy,?_⟩
  intro t ht hz
  let z := AffineMap.lineMap x y t
  have hzline : z ∈ affineSpan ℝ ({x,y} : Set Point) :=
    AffineMap.lineMap_mem_affineSpan_pair t x y
  have hzy : z ≠ y := by
    intro he
    exact ht.2.ne (AffineMap.lineMap_injective ℝ hxy (he.trans (AffineMap.lineMap_apply_one x y).symm))
  have hsame : affineSpan ℝ ({y,z} : Set Point) = affineSpan ℝ ({x,y} : Set Point) :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ x y) hzline hzy.symm
  have hxb : x ∈ bad ⟨z,hz⟩ := by
    change x ∈ affineSpan ℝ ({y,z} : Set Point)
    rw [hsame]
    exact left_mem_affineSpan_pair ℝ x y
  exact hclean (Or.inr (mem_iUnion.mpr ⟨⟨z,hz⟩,hxb⟩))

end D5.S3.Geometry.PlanarTriangulation
