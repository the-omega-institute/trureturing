/- GID: D5/S3/Geometry/PlanarTriangulation/Weights/MinHeight
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal min height lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.MeshBasics
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Tactic

namespace D5.S3.Geometry.PlanarTriangulation

open Set
open scoped BigOperators

/-- A convex representation of a point using one weight per vertex. -/
def represents {ι : Type*} [Fintype ι] (p : ι → Point) (x : Point)
    (w : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∑ i, w i • p i) = x

/-- For any finite planar point family and any prescribed heights, the
    lowest convex representation of a point in its hull is attained. -/
theorem exists_min_height {ι : Type*} [Fintype ι] (p : ι → Point) (hp : Function.Injective p)
    (h : ι → ℝ) {x : Point} (hx : x ∈ convexHull ℝ (range p)) :
    ∃ w, represents p x w ∧
      ∀ u, represents p x u → (∑ i, w i * h i) ≤ (∑ i, u i * h i) := by
  classical
  let B : Set (ι → ℝ) := Set.univ.pi (fun _ => Icc 0 1)
  let E : Set (ι → ℝ) := {w | (∑ i, w i) = 1 ∧ (∑ i, w i • p i) = x}
  have sumC : Continuous fun w : ι → ℝ => ∑ i, w i :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  have mapC : Continuous fun w : ι → ℝ => ∑ i, w i • p i :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const)
  have closedE : IsClosed E := (isClosed_eq sumC continuous_const).inter
    (isClosed_eq mapC continuous_const)
  have heq : {w | represents p x w} = B ∩ E := by
    ext w
    change represents p x w ↔ w ∈ B ∧ w ∈ E
    constructor
    · rintro ⟨h0,h1,h2⟩
      refine ⟨fun i _ => ⟨h0 i,?_⟩,h1,h2⟩
      exact (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans_eq h1
    · rintro ⟨hI,h1,h2⟩
      exact ⟨fun i => (hI i (mem_univ i)).1,h1,h2⟩
  have cmp : IsCompact {w | represents p x w} :=
    heq ▸ ((isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right closedE)
  have hrep : {w | represents p x w}.Nonempty := by
    let P := (Finset.univ : Finset ι).image p
    have hP : (P : Set Point) = range p := by simp [P]
    have hx' : x ∈ convexHull ℝ (P : Set Point) := hP.symm ▸ hx
    obtain ⟨v,h0,h1,h2⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hx'
    refine ⟨v ∘ p, ?_, ?_, ?_⟩
    · intro i
      exact h0 (p i) (Finset.mem_image_of_mem p (Finset.mem_univ i))
    · change (∑ i, v (p i)) = 1
      rw [← Finset.sum_image (fun _ _ _ _ e => hp e)]
      exact h1
    · let g (z : Point) := v z • z
      change (∑ i, g (p i)) = x
      rw [← Finset.sum_image (fun _ _ _ _ e => hp e)]
      exact h2
  have obj : Continuous fun w : ι → ℝ => ∑ i, w i * h i :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)
  exact cmp.exists_isMinOn hrep obj.continuousOn

end D5.S3.Geometry.PlanarTriangulation
