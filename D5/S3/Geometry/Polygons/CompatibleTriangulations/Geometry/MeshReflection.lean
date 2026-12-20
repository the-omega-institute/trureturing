/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/MeshReflection
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Mesh reflection for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FiniteFlipReplay

namespace CompatibleTriangulations

open Set

def meshReflection (z : CTPoint) : CTPoint := (z.1,-z.2)

private theorem meshReflection_involutive : Function.Involutive meshReflection := by
  intro z
  simp [meshReflection]

private def meshReflectionLinear : CTPoint →ₗ[ℝ] CTPoint where
  toFun := meshReflection
  map_add' x y := by
    apply Prod.ext
    · rfl
    · exact neg_add _ _
  map_smul' k x := by
    apply Prod.ext
    · rfl
    · exact (mul_neg _ _).symm

theorem ctDet_meshReflection (a b c : CTPoint) :
    ctDet (meshReflection a) (meshReflection b) (meshReflection c) = -ctDet a b c := by
  unfold meshReflection ctDet
  dsimp
  ring

theorem ctGeneral_meshReflection {I : Type} {p : I → CTPoint}
    (hp : ctGeneral p) : ctGeneral (meshReflection ∘ p) := by
  refine ⟨meshReflection_involutive.injective.comp hp.1,?_⟩
  intro i j k hij hjk hki
  simpa only [Function.comp_apply, ctDet_meshReflection, neg_ne_zero] using hp.2 i j k hij hjk hki

private theorem ctArea_meshReflection {I : Type} (p : I → CTPoint) (S : Set I) :
    ctArea (meshReflection ∘ p) S = meshReflection '' ctArea p S := by
  change convexHull ℝ ((meshReflectionLinear ∘ p) '' S) =
    meshReflectionLinear '' convexHull ℝ (p '' S)
  rw [LinearMap.image_convexHull, image_image]
  rfl

theorem ctMesh_meshReflection {I : Type} {p : I → CTPoint} {R : Set CTPoint} {T : Set (Set I)}
    (h : ctMesh p R T) : ctMesh (meshReflection ∘ p) (meshReflection '' R) T := by
  have hi := meshReflection_involutive.injective
  refine ⟨hi.comp h.1, ?_, h.2.2.1, ?_, ?_⟩
  · intro S hS
    obtain ⟨a,b,c,he,hd⟩ := h.2.1 S hS
    exact ⟨a,b,c,he,by simpa only [Function.comp_apply,ctDet_meshReflection,neg_ne_zero] using hd⟩
  · intro x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨S,hS,hyS⟩ := (h.2.2.2.1 y).mp hy
      refine ⟨S,hS,?_⟩
      rw [ctArea_meshReflection]
      exact mem_image_of_mem _ hyS
    · rintro ⟨S,hS,hx⟩
      rw [ctArea_meshReflection] at hx
      obtain ⟨y,hy,rfl⟩ := hx
      exact ⟨y,(h.2.2.2.1 y).mpr ⟨S,hS,hy⟩,rfl⟩
  · intro S hS U hU
    rw [ctArea_meshReflection, ctArea_meshReflection, ctArea_meshReflection, ← image_inter hi,
      h.2.2.2.2 S hS U hU]

def orientMesh {I : Type} (p : I → CTPoint) (reflect : Bool) : I → CTPoint :=
  if reflect then meshReflection ∘ p else p

theorem ctGeneral_orientMesh {I : Type} {p : I → CTPoint} (hp : ctGeneral p) (r : Bool) :
    ctGeneral (orientMesh p r) := by
  cases r
  · exact hp
  · exact ctGeneral_meshReflection hp

theorem ctMesh_orientMesh_iff {I : Type} {p : I → CTPoint}
    {T : Set (Set I)} (r : Bool) :
    ctMesh (orientMesh p r) (convexHull ℝ (range (orientMesh p r))) T ↔
      ctMesh p (convexHull ℝ (range p)) T := by
  have transfer (q : I → CTPoint)
      (h : ctMesh q (convexHull ℝ (range q)) T) :
      ctMesh (meshReflection ∘ q) (convexHull ℝ (range (meshReflection ∘ q))) T := by
    have hArea : convexHull ℝ (range (meshReflection ∘ q)) =
        meshReflection '' convexHull ℝ (range q) := by
      simpa only [ctArea,image_univ] using ctArea_meshReflection q univ
    rw [hArea]
    exact ctMesh_meshReflection h
  cases r
  · exact Iff.rfl
  · change ctMesh (meshReflection ∘ p) (convexHull ℝ (range (meshReflection ∘ p))) T ↔ _
    refine ⟨fun h => ?_, transfer p⟩
    have hInvol : meshReflection ∘ (meshReflection ∘ p) = p :=
      funext fun x => meshReflection_involutive (p x)
    simpa only [hInvol] using transfer _ h

theorem ctBoundary_orientMesh {I : Type} {p : I → CTPoint} (r : Bool) :
    ctBoundary (orientMesh p r) = ctBoundary p := by
  cases r
  · rfl
  · ext i
    have flipBlock (u v : ℝ) (h : u ≠ 0 ∨ v ≠ 0) : u ≠ 0 ∨ -v ≠ 0 :=
      h.imp id neg_ne_zero.mpr
    change (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
      ∀ j, u*(p j).1+v*(-(p j).2) ≤ u*(p i).1+v*(-(p i).2)) ↔
      (∃ u v : ℝ, (u ≠ 0 ∨ v ≠ 0) ∧
        ∀ j, u*(p j).1+v*(p j).2 ≤ u*(p i).1+v*(p i).2)
    constructor <;> rintro ⟨u,v,h₁,h₂⟩ <;> refine ⟨u,-v,flipBlock u v h₁,?_⟩
    · simpa only [neg_mul, mul_neg] using h₂
    · simpa only [neg_mul, mul_neg,neg_neg] using h₂

end CompatibleTriangulations
