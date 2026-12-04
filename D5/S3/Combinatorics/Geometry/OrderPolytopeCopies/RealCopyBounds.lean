/- GID: D5/S3/Combinatorics/Geometry/OrderPolytopeCopies/RealCopyBounds
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Geometry/OrderPolytopeCopies/RealCopyBounds
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp small-copy lower thresholds for arbitrary real hosts. -/

import D5.S3.Combinatorics.Geometry.OrderPolytopeCopies.ProductShadow

/-! Sharp small-copy lower thresholds for arbitrary real hosts. -/

namespace MouOrderPolytope
open scoped Pointwise

/-- Coordinate change from the order-polytope triangle to the unit coordinate triangle. -/
def shear : Plane ≃+ Plane where
  toFun z := (z.1, z.2 - z.1)
  invFun z := (z.1, z.2 + z.1)
  left_inv := by
    intro z
    exact Prod.ext rfl (sub_add_cancel z.2 z.1)
  right_inv := by
    intro z
    exact Prod.ext rfl (add_sub_cancel_right z.2 z.1)
  map_add' := by
    intro u v
    apply Prod.ext
    · rfl
    · change (u.2 + v.2) - (u.1 + v.1) = (u.2 - u.1) + (v.2 - v.1)
      ring

private theorem realTriangle_map_shear :
    realTriangle.map shear.toEquiv.toEmbedding = standardTriangle := by
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  have h0 : shear.toEquiv.toEmbedding (chainVertex 0) = (0, 0) := by
    change (0, (0 : ℝ) - 0) = (0, 0)
    norm_num
  have h1 : shear.toEquiv.toEmbedding (chainVertex 1) = (0, 1) := by
    change (0, (1 : ℝ) - 0) = (0, 1)
    norm_num
  have h2 : shear.toEquiv.toEmbedding (chainVertex 2) = (1, 0) := by
    change (1, (1 : ℝ) - 1) = (1, 0)
    norm_num
  unfold realTriangle standardTriangle
  rw [hu]
  simp only [Finset.map_insert, Finset.map_singleton, h0, h1, h2]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

open scoped Classical in
private theorem map_add_finset (A B : Finset Plane) :
    (A + B).map shear.toEquiv.toEmbedding =
      A.map shear.toEquiv.toEmbedding + B.map shear.toEquiv.toEmbedding := by
  ext x
  rw [Finset.mem_map, Finset.mem_add]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hu
    exact ⟨shear a, Finset.mem_map.mpr ⟨a, ha, rfl⟩,
      shear b, Finset.mem_map.mpr ⟨b, hb, rfl⟩, (shear.map_add a b).symm⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb
    exact ⟨u + v, Finset.mem_add.mpr ⟨u, hu, v, hv, rfl⟩, shear.map_add u v⟩

open scoped Classical in
private theorem planarCount_le_real_triangle_shadow (A : Finset Plane) (hA : A.card ≤ 7) :
    planarCount A.card ≤ (A + realTriangle).card := by
  let B := A.map shear.toEquiv.toEmbedding
  have he : B + standardTriangle = (A + realTriangle).map shear.toEquiv.toEmbedding := by
    rw [map_add_finset, realTriangle_map_shear]
  have h := planarCount_le_plane_shadow B (by simpa [B] using hA)
  simpa only [he, B, Finset.card_map] using h

theorem vertices_eq_product :
    vertices = realTriangle.product (realTriangle.product realTriangle) := by
  ext x
  rcases x with ⟨a, b, c⟩
  have hp : (a,b,c) ∈ realTriangle.product (realTriangle.product realTriangle) ↔
      a ∈ realTriangle ∧ (b,c) ∈ realTriangle.product realTriangle := Finset.mem_product
  have hq : (b,c) ∈ realTriangle.product realTriangle ↔ b ∈ realTriangle ∧ c ∈ realTriangle :=
    Finset.mem_product
  rw [hp, hq]
  simp only [vertices, realTriangle, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨i,j,k⟩, h⟩
    change (chainVertex i, chainVertex j, chainVertex k) = (a,b,c) at h
    exact ⟨⟨i, congrArg Prod.fst h⟩, ⟨j, congrArg (fun v : Space => v.2.1) h⟩,
      ⟨k, congrArg (fun v : Space => v.2.2) h⟩⟩
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩⟩
    exact ⟨(i,j,k), rfl⟩

open scoped Classical in
private theorem single_scale_shadow (B : Finset Space) (hm : B.card ≤ 7) :
    threshold B.card ≤ (B + vertices).card := by
  rw [vertices_eq_product]
  exact product_shadow_bound realTriangle planarCount_le_real_triangle_shadow B hm

/-- A finite real host supporting m ≤ 7 distinct positive scaled translates has at
least the indicated number of points. -/
theorem threshold_le_host (S : Finset Space) (m : ℕ) (hm : m ≤ 7)
    (hfit : m ≤ (fittingCopies S).card) : threshold m ≤ S.card := by
  obtain ⟨A, hA, hcard⟩ := Finset.exists_subset_card_eq hfit
  have hsub := (copyUnion_subset_iff A S).mpr
    (fun p hp => (mem_fittingCopies S p).mp (hA hp))
  have h := threshold_of_single_scale single_scale_shadow A (hcard ▸ hm)
  rw [hcard] at h
  exact h.trans (Finset.card_le_card hsub)

end MouOrderPolytope
