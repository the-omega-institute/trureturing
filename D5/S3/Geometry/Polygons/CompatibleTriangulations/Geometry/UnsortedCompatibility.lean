/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/UnsortedCompatibility
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Unsorted compatibility for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SortedReduction

namespace CompatibleTriangulations

theorem compatible_of_sorted {n : Nat} (hn : 3 ≤ n)
    (step : ∀ (p q : Fin n → CTPoint), ctGeneral p → ctGeneral q →
      StrictMono (fun i => (p i).1) → StrictMono (fun i => (q i).1) →
      (ctBoundary p).ncard = (ctBoundary q).ncard →
      ∃ f : Fin n ≃ Fin n, ctCompatible p (q ∘ f))
    {p q : Fin n → CTPoint} (hp : ctGeneral p) (hq : ctGeneral q)
    (hh : (ctBoundary p).ncard = (ctBoundary q).ncard) :
    ∃ f : Fin n ≃ Fin n, ctCompatible p (q ∘ f) := by
  obtain ⟨s,e,hhp⟩ := sorted_shear hp
  obtain ⟨t,g,hhq⟩ := sorted_shear hq
  let u := ReflexivityWalk.shear s ∘ p ∘ e
  let v := ReflexivityWalk.shear t ∘ q ∘ g
  have hpu := ctGeneral_shear (ctGeneral_relabel hp e) s
  have hqv := ctGeneral_shear (ctGeneral_relabel hq g) t
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have heq : (ctBoundary u).ncard = (ctBoundary v).ncard := by
    change (ctBoundary (ReflexivityWalk.shear s ∘ (p ∘ e))).ncard =
      (ctBoundary (ReflexivityWalk.shear t ∘ (q ∘ g))).ncard
    rw [← ctBoundary_eq_of_sameOrderType (ctGeneral_relabel hp e) hpu
      (ctSameOrderType_shear (p ∘ e) s)]
    rw [← ctBoundary_eq_of_sameOrderType (ctGeneral_relabel hq g) hqv
      (ctSameOrderType_shear (q ∘ g) t)]
    rwa [ctBoundary_ncard_relabel, ctBoundary_ncard_relabel]
  obtain ⟨f, hf⟩ := step u v hpu hqv hhp hhq heq
  have horiginal : ctCompatible (p ∘ e) (q ∘ g ∘ f) :=
    (ctCompatible_shear_iff (p ∘ e) (q ∘ g ∘ f) s t).mp hf
  have hr := ctCompatible_relabel _ _ e.symm horiginal
  refine ⟨e.symm.trans (f.trans g), ?_⟩
  have hfirst : (p ∘ e) ∘ e.symm = p :=
    funext fun i => congrArg p (e.apply_symm_apply i)
  rw [hfirst] at hr
  exact hr

end CompatibleTriangulations
