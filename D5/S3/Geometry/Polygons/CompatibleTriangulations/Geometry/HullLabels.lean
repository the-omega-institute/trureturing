/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/HullLabels
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Hull labels for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.MeshRelabel

namespace CompatibleTriangulations

open Set

def edgeSupports {I : Type} (p : I → CTPoint) (i j : I) : Prop :=
  i ≠ j ∧ ((∀ k, k ≠ i → k ≠ j → 0 < ctDet (p i) (p j) (p k)) ∨
    (∀ k, k ≠ i → k ≠ j → ctDet (p i) (p j) (p k) < 0))

private theorem supports_boundary {I : Type} (p : I → CTPoint)
    (hp : ctGeneral p) {i j : I}
    (hedge : edgeSupports p i j) : i ∈ ctBoundary p := by
  let dx := (p j).1 - (p i).1
  let dy := (p j).2 - (p i).2
  have directions (sign : ℝ)
      (hs : sign = 1 ∨ sign = -1)
      (h : ∀ k, k ≠ i → k ≠ j → 0 ≤ sign * ctDet (p i) (p j) (p k))
      (hne : dx ≠ 0 ∨ dy ≠ 0) : i ∈ ctBoundary p := by
    have hsign : sign ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    refine ⟨sign * dy, -sign * dx, ?_, ?_⟩
    · rcases hne with hdx | hdy
      · exact Or.inr (mul_ne_zero (neg_ne_zero.mpr hsign) hdx)
      · exact Or.inl (mul_ne_zero hsign hdy)
    · intro k
      by_cases hki : k = i
      · subst k
        exact le_rfl
      by_cases hkj : k = j
      · subst k
        dsimp [dx,dy]
        apply le_of_eq
        ring
      have hk := h k hki hkj
      unfold ctDet at hk
      dsimp [dx, dy]
      apply sub_nonneg.mp
      rw [show
        (sign * ((p j).2 - (p i).2) * (p i).1 +
            -sign * ((p j).1 - (p i).1) * (p i).2) -
          (sign * ((p j).2 - (p i).2) * (p k).1 +
            -sign * ((p j).1 - (p i).1) * (p k).2) =
          sign * (((p j).1 - (p i).1) * ((p k).2 - (p i).2) -
            ((p j).2 - (p i).2) * ((p k).1 - (p i).1)) by ring]
      exact hk
  have hxy (hp : p i ≠ p j) : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra! h
    apply hp
    exact Prod.ext (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm
  have hne := hxy (hp.1.ne hedge.1)
  rcases hedge.2 with h | h
  · exact directions 1 (Or.inl rfl) (fun k hki hkj => by simpa using (h k hki hkj).le) hne
  · exact directions (-1) (Or.inr rfl)
      (fun k hki hkj => by simpa using neg_nonneg.mpr (h k hki hkj).le) hne

theorem boundary_iff_supporting_edge {I : Type} [Fintype I] [Nontrivial I]
    (p : I → CTPoint) (hp : ctGeneral p) (i : I) :
    i ∈ ctBoundary p ↔ ∃ j, edgeSupports p i j := by
  classical
  constructor
  · rintro ⟨u,v,huv,hs⟩
    let X (k : I) := -(u * ((p k).1 - (p i).1) + v * ((p k).2 - (p i).2))
    let Y (k : I) := -v * ((p k).1 - (p i).1) + u * ((p k).2 - (p i).2)
    have Xnonneg (k : I) : 0 ≤ X k := by
      have hk := hs k
      dsimp [X]
      linarith
    have hcoeff : 0 < u^2 + v^2 := by
      rcases huv with h | h
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
    have determinant (j k : I) :
        X j * Y k - Y j * X k = -(u^2 + v^2) * ctDet (p i) (p j) (p k) := by
      unfold X Y ctDet
      ring
    have distinct_determinant {j k : I} (hji : j ≠ i) (hki : k ≠ i)
        (hkj : k ≠ j) : ctDet (p i) (p j) (p k) ≠ 0 :=
      hp.2 i j k hji.symm hkj.symm hki
    by_cases onLine : ∃ j, j ≠ i ∧ X j = 0
    · obtain ⟨j,hji,hj⟩ := onLine
      have hjY : Y j ≠ 0 := by
        intro h
        apply hji (hp.1 ?_)
        have prodCoords :
            (u^2+v^2) * ((p j).1 - (p i).1) = -u * X j - v * Y j ∧
            (u^2+v^2) * ((p j).2 - (p i).2) = -v * X j + u * Y j := by
          unfold X Y
          constructor <;> ring
        rw [hj,h] at prodCoords
        apply Prod.ext
        · apply sub_eq_zero.mp
          nlinarith [prodCoords.1]
        · apply sub_eq_zero.mp
          nlinarith [prodCoords.2]
      have hz (k : I) (hki : k ≠ i) (hkj : k ≠ j) : 0 < X k := by
        apply lt_of_le_of_ne (Xnonneg k)
        intro he
        have hd := determinant j k
        rw [hj, ← he, zero_mul, mul_zero, sub_zero] at hd
        exact (mul_ne_zero (neg_ne_zero.mpr hcoeff.ne') (distinct_determinant hji hki hkj))
          hd.symm
      refine ⟨j,hji.symm,?_⟩
      rcases lt_or_gt_of_ne hjY with h | h
      · right
        intro k hki hkj
        have hd := determinant j k
        rw [hj, zero_mul, zero_sub] at hd
        have hp' := mul_neg_of_neg_of_pos h (hz k hki hkj)
        have hdet := distinct_determinant hji hki hkj
        rcases lt_or_gt_of_ne hdet with hs' | hs'
        · exact hs'
        · linarith only [hd, hp', mul_neg_of_neg_of_pos (neg_neg_of_pos hcoeff) hs']
      · left
        intro k hki hkj
        have hd := determinant j k
        rw [hj, zero_mul, zero_sub] at hd
        have hp' := mul_pos h (hz k hki hkj)
        have hdet := distinct_determinant hji hki hkj
        rcases lt_or_gt_of_ne hdet with hs' | hs'
        · linarith only [hd, hp', mul_pos_of_neg_of_neg (neg_neg_of_pos hcoeff) hs']
        · exact hs'
    · have hX (k : I) (hk : k ≠ i) : 0 < X k :=
        lt_of_le_of_ne (Xnonneg k) (fun h => onLine ⟨k,hk,h.symm⟩)
      obtain ⟨j,hj,hle⟩ := Finset.exists_min_image (Finset.univ.erase i)
        (fun k => Y k / X k) (by
          obtain ⟨j,hj⟩ := exists_ne i
          exact ⟨j,Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩)
      have hji := (Finset.mem_erase.mp hj).1
      refine ⟨j,hji.symm,Or.inr ?_⟩
      intro k hki hkj
      have hslope := hle k (Finset.mem_erase.mpr ⟨hki,Finset.mem_univ _⟩)
      have hprod := (div_le_div_iff₀ (hX j hji) (hX k hki)).mp hslope
      have hd := determinant j k
      rcases lt_or_gt_of_ne (distinct_determinant hji hki hkj) with hn | hn
      · exact hn
      · linarith only [hd, hprod, mul_neg_of_neg_of_pos (neg_neg_of_pos hcoeff) hn]
  · rintro ⟨j,hj⟩
    exact supports_boundary p hp hj

end CompatibleTriangulations
