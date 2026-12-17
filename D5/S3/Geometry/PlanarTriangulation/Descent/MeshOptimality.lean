/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/MeshOptimality
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal mesh optimality lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.FiniteDescent
import D5.S3.Geometry.PlanarTriangulation.MeshInterpolation

namespace D5.S3.Geometry.PlanarTriangulation

open Set Finset

def globallySupported {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (h : ι → ℝ) (T : Set (Set Point)) : Prop :=
  ∀ S, indexedMesh p T S →
    ∃ f : Point →ᵃ[ℝ] ℝ, (∀ i ∈ S, f (p i) = h i) ∧ ∀ i, f (p i) ≤ h i

/-- A plane supporting the lifted vertices certifies the minimum for
    every convex combination in its triangle. -/
theorem minimum_on_supported_face {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (h : ι → ℝ) (f : Point →ᵃ[ℝ] ℝ) (S : Finset ι)
    (hs : ∀ i ∈ S, f (p i) = h i) (hf : ∀ i, f (p i) ≤ h i)
    {x : Point} {w : ι → ℝ} (hw : represents p x w) (hwS : supportedOn S w) :
    ∀ u, represents p x u → (∑ i, w i * h i) ≤ (∑ i, u i * h i) := by
  classical
  have map_w (u : ι → ℝ) (hu : represents p x u) : f x = ∑ i, u i * f (p i) := by
    have hh := Finset.map_affineCombination (Finset.univ : Finset ι) p u hu.2.1 f
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hu.2.1,
      Finset.affineCombination_eq_linear_combination _ _ _ hu.2.1,hu.2.2] at hh
    simpa only [Function.comp_apply,smul_eq_mul] using hh
  intro u hu
  calc
    (∑ i, w i * h i) = ∑ i, w i * f (p i) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ S
      · rw [hs i hi]
      · rw [hwS i hi,zero_mul,zero_mul]
    _ = f x := (map_w w hw).symm
    _ ≤ ∑ i, u i * h i := (map_w u hu).symm ▸
      (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (hu.1 i)))

/-- With generic lifting heights, two meshes supported from below consist
    of the same triangles. -/
theorem mesh_unique_of_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Point) (hp : Function.Injective p) (h : ι → ℝ)
    (hg : GeneralHeights p h)
    (hind : ∀ S : Finset ι, S.card ≤ 3 → AffineIndependent ℝ (fun i : S => p i))
    {T U : Set (Set Point)} (hT : FullMesh (Set.range p) T)
    (hU : FullMesh (Set.range p) U) (ht : globallySupported p h T)
    (hu : globallySupported p h U) : T = U := by
  classical
  have inclusion {X Y : Set (Set Point)} (hX : FullMesh (Set.range p) X)
      (hY : FullMesh (Set.range p) Y) (hx : globallySupported p h X)
      (hy : globallySupported p h Y) : X ⊆ Y := by
    intro A hA
    let vertices (C : Set Point) : Finset ι :=
      Finset.univ.filter (fun i => p i ∈ C)
    have image_eq (C : Set Point) (hc : C ⊆ Set.range p) :
        p '' (vertices C : Set ι) = C := by
      ext z
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact (mem_filter.mp hi).2
      · intro hz
        obtain ⟨i,rfl⟩ := hc hz
        exact ⟨i,mem_filter.mpr ⟨Finset.mem_univ _,hz⟩,rfl⟩
    let S := vertices A
    have hEq : p '' (S : Set ι) = A := image_eq A (hX.1 A hA).1
    have hS : S.card = 3 := by
      have hs := (hX.1 A hA).2
      rw [← hEq,ncard_image_of_injective _ hp,ncard_coe_finset] at hs
      exact hs
    have hsx : indexedMesh p X S := by unfold indexedMesh; rwa [hEq]
    let w (i : ι) : ℝ := if i ∈ S then 1/3 else 0
    let z : Point := ∑ i, w i • p i
    have hw : represents p z w := by
      refine ⟨fun i => by simp only [w]; split <;> norm_num, ?_,rfl⟩
      simp [w, hS]
    have hwS : supportedOn S w := fun i hi => ite_eq_right hi
    have hz := supported_hull_from_weights p S hw hwS
    have hz' : z ∈ convexHull ℝ (Set.range p) := convexHull_mono (image_subset_range _ _) hz
    obtain ⟨B,hB,hBz⟩ := hY.2.2.1 z hz'
    let R := vertices B
    have hR : p '' (R : Set ι) = B := image_eq B (hY.1 B hB).1
    have hRY : indexedMesh p Y R := by unfold indexedMesh; rwa [hR]
    obtain ⟨v,hv,hvS⟩ := weights_from_supported_hull p hp R (hR.symm ▸ hBz)
    obtain ⟨f,hfs,hf⟩ := hx S hsx
    obtain ⟨g,hgs,hgg⟩ := hy R hRY
    have hww : w = v := unique_min_height p h hg hind hw hv
      (minimum_on_supported_face p h f S hfs hf hw hwS)
      (minimum_on_supported_face p h g R hgs hgg hv hvS)
    have hin : S ⊆ R := by
      intro i hi
      by_contra hmiss
      have he : w i = 0 := hww.symm ▸ hvS i hmiss
      simp [w,hi] at he
    have hab : A ⊆ B := by rw [← hEq, ← hR]; exact image_mono (by exact_mod_cast hin)
    have hAB := Set.eq_of_subset_of_ncard_le hab (by rw [(hX.1 A hA).2,(hY.1 B hB).2])
      ((Set.finite_range p).subset (hY.1 B hB).1)
    exact hAB.symm ▸ hB
  exact Set.Subset.antisymm (inclusion hT hU ht hu) (inclusion hU hT hu ht)

end D5.S3.Geometry.PlanarTriangulation
