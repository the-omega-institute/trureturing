/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshPair
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh pair for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.FullOrderType

namespace CompatibleTriangulations

open Set

/-- Replacing two faces by two faces with the same covered region preserves
coverage and the labels used, provided the pairwise tests for new faces hold. -/
theorem ctMesh_replace_pair {I : Type} (p : I → CTPoint) (R : Set CTPoint)
    (T : Set (Set I)) (A B C D : Set I)
    (h : ctMesh p R (insert A (insert B T)))
    (hcover : ctArea p A ∪ ctArea p B = ctArea p C ∪ ctArea p D)
    (hlabels : A ∪ B = C ∪ D)
    (hnew : ∀ S ∈ ({C,D} : Set (Set I)),
      ∃ a b c, S = {a,b,c} ∧ ctDet (p a) (p b) (p c) ≠ 0)
    (hcross : ∀ S ∈ ({C,D} : Set (Set I)), ∀ U ∈ T,
      ctArea p S ∩ ctArea p U = ctArea p (S ∩ U))
    (hcd : ctArea p C ∩ ctArea p D = ctArea p (C ∩ D)) :
    ctMesh p R (insert C (insert D T)) := by
  obtain ⟨hinj, htri, hl, hc, hi⟩ := h
  have member_pair {X Y : Set I} {S : Set I} :
      S ∈ insert X (insert Y T) ↔ S ∈ ({X,Y} : Set (Set I)) ∨ S ∈ T := by
    simp only [mem_insert_iff, mem_singleton_iff, or_assoc]
  refine ⟨hinj, ?_, ?_, ?_, ?_⟩
  · intro S hs
    rcases member_pair.mp hs with hp | ht
    · exact hnew S hp
    · exact htri S (member_pair.mpr (Or.inr ht))
  · intro i
    obtain ⟨S, hs, hm⟩ := hl i
    rcases member_pair.mp hs with hAB | ht
    · have hAB' : i ∈ A ∪ B := by
        rcases (show S = A ∨ S = B by simpa using hAB) with rfl | rfl
        · exact Or.inl hm
        · exact Or.inr hm
      rw [hlabels] at hAB'
      exact hAB'.elim (fun hx => ⟨C, by simp, hx⟩) (fun hx => ⟨D, by simp, hx⟩)
    · exact ⟨S, member_pair.mpr (Or.inr ht), hm⟩
  · intro x
    have area_pair (X Y : Set I) :
        (∃ S ∈ insert X (insert Y T), x ∈ ctArea p S) ↔
          x ∈ ctArea p X ∪ ctArea p Y ∨ ∃ S ∈ T, x ∈ ctArea p S := by
      constructor
      · rintro ⟨S, hs, hx⟩
        rcases member_pair.mp hs with hXY | ht
        · rcases (show S = X ∨ S = Y by simpa using hXY) with rfl | rfl
          · exact Or.inl (Or.inl hx)
          · exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨S, ht, hx⟩
      · rintro (hx | ⟨S, ht, hx⟩)
        · exact hx.elim (fun hm => ⟨X, by simp, hm⟩) (fun hm => ⟨Y, by simp, hm⟩)
        · exact ⟨S, member_pair.mpr (Or.inr ht), hx⟩
    rw [hc, area_pair A B, area_pair C D, hcover]
  · intro S hs U hu
    rcases member_pair.mp hs with hs | hs <;> rcases member_pair.mp hu with hu | hu
    · have hS : S = C ∨ S = D := by simpa using hs
      have hU : U = C ∨ U = D := by simpa using hu
      rcases hS with rfl | rfl <;> rcases hU with rfl | rfl
      · rw [inter_self, inter_self]
      · exact hcd
      · rw [inter_comm (ctArea p S), inter_comm S]
        exact hcd
      · rw [inter_self, inter_self]
    · exact hcross S hs U hu
    · rw [inter_comm (ctArea p S), inter_comm S]
      exact hcross U hu S hs
    · exact hi S (member_pair.mpr (Or.inr hs)) U (member_pair.mpr (Or.inr hu))

end CompatibleTriangulations
