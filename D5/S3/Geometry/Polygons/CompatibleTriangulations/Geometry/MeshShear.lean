/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshShear
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh shear for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.OrderedRepresentative

namespace CompatibleTriangulations

open Set

private def shearLinear (t : ℝ) : CTPoint →ₗ[ℝ] CTPoint where
  toFun := ReflexivityWalk.shear t
  map_add' x y := by
    apply Prod.ext
    · change x.1 + y.1 + t * (x.2 + y.2) = x.1 + t*x.2 + (y.1 + t*y.2)
      ring
    · rfl
  map_smul' k x := by
    apply Prod.ext
    · change k*x.1 + t*(k*x.2) = k*(x.1 + t*x.2)
      ring
    · rfl

private theorem shear_cancel (t : ℝ) (x : CTPoint) :
    ReflexivityWalk.shear (-t) (ReflexivityWalk.shear t x) = x := by
  apply Prod.ext
  · change x.1 + t*x.2 + (-t)*x.2 = x.1
    ring
  · rfl

theorem ctArea_shear {I : Type} (p : I → CTPoint) (t : ℝ) (S : Set I) :
    ctArea (ReflexivityWalk.shear t ∘ p) S = ReflexivityWalk.shear t '' ctArea p S := by
  change convexHull ℝ ((shearLinear t ∘ p) '' S) =
    shearLinear t '' convexHull ℝ (p '' S)
  rw [LinearMap.image_convexHull, image_image]
  rfl


theorem ctMesh_shear {I : Type} {p : I → CTPoint} {R : Set CTPoint} {T : Set (Set I)}
    (t : ℝ) (h : ctMesh p R T) :
    ctMesh (ReflexivityWalk.shear t ∘ p) (ReflexivityWalk.shear t '' R) T := by
  rcases h with ⟨hp, htri, hlabel, hcover, hinter⟩
  have hinj := ReflexivityWalk.shear_injective t
  refine ⟨hinj.comp hp, ?_, hlabel, ?_, ?_⟩
  · intro S hS
    obtain ⟨a,b,c,he,hd⟩ := htri S hS
    refine ⟨a,b,c,he,?_⟩
    change ReflexivityWalk.turn66 (ReflexivityWalk.shear t (p a))
      (ReflexivityWalk.shear t (p b)) (ReflexivityWalk.shear t (p c)) ≠ 0
    rw [ReflexivityWalk.turn_shear]
    exact hd
  · intro x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨S,hS,hyS⟩ := (hcover y).mp hy
      exact ⟨S,hS,(ctArea_shear p t S).symm ▸ mem_image_of_mem _ hyS⟩
    · rintro ⟨S,hS,hx⟩
      rw [ctArea_shear] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      exact ⟨y,(hcover y).mpr ⟨S,hS,hy⟩,rfl⟩
  · intro S hS U hU
    rw [ctArea_shear, ctArea_shear, ctArea_shear, ← image_inter hinj, hinter S hS U hU]

private theorem convexHull_range_shear {I : Type} (p : I → CTPoint) (t : ℝ) :
    convexHull ℝ (range (ReflexivityWalk.shear t ∘ p)) =
      ReflexivityWalk.shear t '' convexHull ℝ (range p) := by
  simpa only [ctArea, image_univ] using ctArea_shear p t univ

theorem ctCompatible_shear_iff {I : Type} (p q : I → CTPoint) (s t : ℝ) :
    ctCompatible (ReflexivityWalk.shear s ∘ p) (ReflexivityWalk.shear t ∘ q) ↔
      ctCompatible p q := by
  have transport {a b : I → CTPoint} (u v : ℝ) (h : ctCompatible a b) :
      ctCompatible (ReflexivityWalk.shear u ∘ a) (ReflexivityWalk.shear v ∘ b) := by
    obtain ⟨T,ha,hb⟩ := h
    refine ⟨T, ?_, ?_⟩
    · rw [convexHull_range_shear]
      exact ctMesh_shear _ ha
    · rw [convexHull_range_shear]
      exact ctMesh_shear _ hb
  refine ⟨?_, transport s t⟩
  intro h
  have hp : ReflexivityWalk.shear (-s) ∘ (ReflexivityWalk.shear s ∘ p) = p :=
    funext fun i => shear_cancel s (p i)
  have hq : ReflexivityWalk.shear (-t) ∘ (ReflexivityWalk.shear t ∘ q) = q :=
    funext fun i => shear_cancel t (q i)
  simpa only [hp,hq] using transport (-s) (-t) h

end CompatibleTriangulations
