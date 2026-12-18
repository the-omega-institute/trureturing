/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/OrderedRepresentative
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Ordered representative for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.Signotope
import D5.S3.Geometry.Polygons.WeightedReflexivity.Polygonalization
import Mathlib.Data.Fin.Tuple.Sort

namespace CompatibleTriangulations

theorem ctGeneral_relabel {I J : Type} {p : I → CTPoint} (hp : ctGeneral p)
    (e : J ≃ I) : ctGeneral (p ∘ e) := by
  exact ⟨hp.1.comp e.injective, fun a b c hab hbc hca =>
    hp.2 _ _ _ (e.injective.ne hab) (e.injective.ne hbc) (e.injective.ne hca)⟩

theorem ctGeneral_shear {n : ℕ} {p : Fin n → CTPoint}
    (hp : ctGeneral p) (t : ℝ) : ctGeneral (ReflexivityWalk.shear t ∘ p) := by
  refine ⟨(ReflexivityWalk.shear_injective t).comp hp.1, ?_⟩
  intro a b c hab hbc hca
  change ReflexivityWalk.turn66 (ReflexivityWalk.shear t (p a))
    (ReflexivityWalk.shear t (p b)) (ReflexivityWalk.shear t (p c)) ≠ 0
  simp only [ReflexivityWalk.turn_shear]
  exact hp.2 a b c hab hbc hca

theorem ctSameOrderType_shear {I : Type} (p : I → CTPoint) (t : ℝ) :
    ctSameOrderType p (ReflexivityWalk.shear t ∘ p) := by
  intro a b c
  change
    (0 < ReflexivityWalk.turn66 (p a) (p b) (p c) ↔
      0 < ReflexivityWalk.turn66 (ReflexivityWalk.shear t (p a)) (ReflexivityWalk.shear t (p b))
        (ReflexivityWalk.shear t (p c))) ∧
    (ReflexivityWalk.turn66 (p a) (p b) (p c) < 0 ↔
      ReflexivityWalk.turn66 (ReflexivityWalk.shear t (p a)) (ReflexivityWalk.shear t (p b))
        (ReflexivityWalk.shear t (p c)) < 0)
  rw [ReflexivityWalk.turn_shear]
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem ctOrderType_has_horizontal_representative {n : ℕ}
    {p : Fin n → CTPoint} (hp : ctGeneral p) :
    ∃ (q : Fin n → CTPoint) (e : Equiv.Perm (Fin n)),
      ctGeneral q ∧ ctSameOrderType (p ∘ e) q ∧ StrictMono (fun i => (q i).1) := by
  obtain ⟨t, ht⟩ := ReflexivityWalk.exists_distinct_horizontal p hp.1
  let f : Fin n → ℝ := fun i => (ReflexivityWalk.shear t (p i)).1
  let e := Tuple.sort f
  let q := ReflexivityWalk.shear t ∘ p ∘ e
  refine ⟨q, e, ctGeneral_shear (ctGeneral_relabel hp e) t, ctSameOrderType_shear (p ∘ e) t, ?_⟩
  have hmono : Monotone (f ∘ e) := Tuple.monotone_sort f
  exact hmono.strictMono_of_injective (ht.comp e.injective)

theorem ctOrderType_has_signotope_representative {n : ℕ}
    {p : Fin n → CTPoint} (hp : ctGeneral p) :
    ∃ (q : Fin n → CTPoint) (e : Equiv.Perm (Fin n)),
      ctGeneral q ∧ ctSameOrderType (p ∘ e) q ∧
      ∀ a b c d : Fin n, a < b → b < c → c < d →
        ctSignotope (ctDet (q a) (q b) (q c)) (ctDet (q a) (q b) (q d))
          (ctDet (q a) (q c) (q d)) (ctDet (q b) (q c) (q d)) := by
  obtain ⟨q,e,hq,he,hm⟩ := ctOrderType_has_horizontal_representative hp
  refine ⟨q,e,hq,he,fun a b c d hab hbc hcd => ?_⟩
  exact ctSignotope_of_horizontal_order _ _ _ _ (hm hab) (hm hbc) (hm hcd)
    (hq.2 _ _ _ hab.ne (hbc.trans hcd).ne (hab.trans (hbc.trans hcd)).ne.symm)
    (hq.2 _ _ _ (hab.trans hbc).ne hcd.ne (hab.trans (hbc.trans hcd)).ne.symm)

end CompatibleTriangulations
