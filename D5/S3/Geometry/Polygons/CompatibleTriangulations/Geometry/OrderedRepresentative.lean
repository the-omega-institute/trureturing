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

end CompatibleTriangulations
