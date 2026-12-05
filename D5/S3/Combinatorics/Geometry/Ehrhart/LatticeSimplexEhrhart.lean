/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart]
   utility: none
   digest: The Ehrhart numerator of a lattice simplex counts elements of its simplex group by height. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.LatticePolytopeEhrhart
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
open Finset PowerSeries
open scoped BigOperators PowerSeries Pointwise
namespace D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup

variable {d : ℕ}

def simplexHull (v : Vertices d → ZPoint d) : Set (RPoint d) :=
  convexHull ℝ (Set.range (castVector ∘ v))

@[simp] theorem liftVertices_zero (v : Vertices d → ZPoint d) (j : Vertices d) :
    liftVertices v 0 j = 1 := rfl

def vertexCombination (v : Vertices d → ZPoint d) : (Vertices d → ℝ) →ₗ[ℝ] RPoint d :=
  ((realMatrix (liftVertices v)).submatrix Fin.succ id).mulVecLin

private theorem vertexCombination_apply (v : Vertices d → ZPoint d) (x : Vertices d → ℝ) (i : Fin d) :
    vertexCombination v x i = (realMatrix (liftVertices v)).mulVec x i.succ := rfl

@[simp] private theorem vertexCombination_single (v : Vertices d → ZPoint d) (j : Vertices d) :
    vertexCombination v (Pi.single j 1) = castVector (v j) := by
  ext i
  rw [vertexCombination_apply, Matrix.mulVec_single]
  simp [realMatrix, liftVertices, castVector]

private def barycentricWeights (d : ℕ) : Set (Vertices d → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

private theorem single_mem_barycentricWeights (j : Vertices d) :
    Pi.single j 1 ∈ barycentricWeights d :=
  ⟨le_update_iff.2 ⟨zero_le_one, fun _ _ => le_rfl⟩, by simp⟩

private theorem convexHull_basis_eq_weights :
    convexHull ℝ (Set.range (fun j : Vertices d => Pi.single j (1 : ℝ))) =
      barycentricWeights d := by
  refine Set.Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro _ ⟨i, rfl⟩
    exact single_mem_barycentricWeights i
  · intro f hf g hg a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hf.1 i)) (mul_nonneg hb (hg.1 i)), ?_⟩
    simp_rw [Pi.add_apply, Pi.smul_apply]
    rwa [sum_add_distrib, ← smul_sum, ← smul_sum, hf.2, hg.2, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one]
  · rintro w ⟨hw₀, hw₁⟩
    exact mem_convexHull_of_exists_fintype w _ hw₀ hw₁ Set.mem_range_self
      (pi_eq_sum_univ' w).symm

private theorem simplexHull_eq_image (v : Vertices d → ZPoint d) :
    simplexHull v = vertexCombination v '' barycentricWeights d := by
  rw [← convexHull_basis_eq_weights, LinearMap.image_convexHull, ← Set.range_comp]
  exact congrArg (fun f => convexHull ℝ (Set.range f))
    (show castVector ∘ v = _ from (funext (vertexCombination_single v)).symm)

theorem lift_det_ne_zero (v : Vertices d → ZPoint d)
    (hv : AffineIndependent ℝ (castVector ∘ v)) : (liftVertices v).det ≠ 0 := by
  let M := realMatrix (liftVertices v)
  have hker : ∀ w : Vertices d → ℝ, M.mulVec w = 0 → w = 0 := by
    intro w hw
    have hsum : ∑ i, w i = 0 := by
      simpa only [M, mulVec_zero (liftVertices v) (liftVertices_zero v), Pi.zero_apply] using congrFun hw 0
    apply funext
    apply (affineIndependent_iff_of_fintype ℝ (castVector ∘ v)).mp hv w
    · exact hsum
    · ext i
      rw [Finset.weightedVSub_eq_linear_combination _ hsum]
      simpa [M, Matrix.mulVec, dotProduct, realMatrix, liftVertices, castVector, mul_comm] using congrFun hw i.succ
  have hinj : Function.Injective M.mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    exact hker _ (by
      change (Matrix.toLin' M) (x - y) = 0
      rw [map_sub, Matrix.toLin'_apply, Matrix.toLin'_apply, h, sub_self])
  have hdet : M.det ≠ 0 := ((M.isUnit_iff_isUnit_det).mp (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
  intro hz
  apply hdet
  rw [show M.det = ((liftVertices v).det : ℝ) by simp [M, realMatrix, ← Int.cast_det], hz]
  simp

private theorem dilate_simplex_mem (v : Vertices d → ZPoint d) (m : ℕ) (y : RPoint d) :
    y ∈ (m : ℝ) • simplexHull v ↔ ∃ x : Vertices d → ℝ, (∀ i, 0 ≤ x i) ∧
      ∑ i, x i = (m : ℝ) ∧ vertexCombination v x = y := by
  rw [simplexHull_eq_image]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨(m : ℝ) • w, fun i => mul_nonneg (Nat.cast_nonneg _) (hw.1 i), ?_, ?_⟩
    · simp [Pi.smul_apply, smul_eq_mul, ← mul_sum, hw.2]
    · exact map_smul _ _ _
  · rintro ⟨x, hx, hs, rfl⟩
    by_cases hm : m = 0
    · subst m
      have hx0 : x = 0 := by
        funext i
        exact (sum_eq_zero_iff_of_nonneg (fun j _ => hx j)).mp (by simpa using hs) i (mem_univ i)
      rw [hx0, map_zero]
      have h : Pi.single (0 : Vertices d) 1 ∈ barycentricWeights d :=
        single_mem_barycentricWeights 0
      exact ⟨_, Set.mem_image_of_mem _ h, by simp⟩
    · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      let w := (m : ℝ)⁻¹ • x
      have hw : w ∈ barycentricWeights d := by
        refine ⟨fun i => mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (hx i), ?_⟩
        simp [w, Pi.smul_apply, smul_eq_mul, ← mul_sum, hs, hm']
      refine ⟨_, Set.mem_image_of_mem _ hw, ?_⟩
      change (m : ℝ) • vertexCombination v w = vertexCombination v x
      rw [← map_smul]
      simp [w, smul_smul, hm']

private def addLevel (m : ℕ) : ZPoint d ≃ {z : Vertices d → ℤ // z 0 = (m : ℤ)} where
  toFun z := ⟨Fin.cases (m : ℤ) z, rfl⟩
  invFun z i := z.val i.succ
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact z.property.symm

private def coneSliceEquivLevels (v : Vertices d → ZPoint d) (hA : (liftVertices v).det ≠ 0)
    (m : ℕ) : ConeSlice (liftVertices v) hA m ≃
      {z : {z : Vertices d → ℤ // z 0 = (m : ℤ)} //
        ∀ i, 0 ≤ (realEquiv (liftVertices v) hA).symm (castVector z.val) i} where
  toFun z := ⟨⟨z.val.val, z.property⟩, z.val.property⟩
  invFun z := ⟨⟨z.val.val, z.property⟩, z.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The height-m cone slice is exactly the lattice points in the m-th dilate. -/
def dilateEquivConeSlice (v : Vertices d → ZPoint d) (hA : (liftVertices v).det ≠ 0)
    (m : ℕ) : DilatePoints (simplexHull v) m ≃ ConeSlice (liftVertices v) hA m := by
  let A := liftVertices v
  let e := realEquiv A hA
  have h (z : ZPoint d) : castVector z ∈ (m : ℝ) • simplexHull v ↔
      ∀ i, 0 ≤ e.symm (castVector ((addLevel m) z).val) i := by
    rw [dilate_simplex_mem]
    let w := castVector ((addLevel m) z).val
    have hw0 : w 0 = (m : ℝ) := rfl
    have hws (i : Fin d) : w i.succ = castVector z i := rfl
    have he (x : Vertices d → ℝ) : e x = w ↔
        (∑ i, x i) = (m : ℝ) ∧ vertexCombination v x = castVector z := by
      constructor
      · intro h
        constructor
        · simpa only [e, realEquiv_apply, A, mulVec_zero _ (liftVertices_zero v), hw0] using congrFun h 0
        · funext i
          simpa only [e, realEquiv_apply, A, ← vertexCombination_apply, hws] using congrFun h i.succ
      · rintro ⟨hs, hp⟩
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa only [e, realEquiv_apply, A, mulVec_zero _ (liftVertices_zero v), hw0] using hs
        · simpa only [e, realEquiv_apply, A, ← vertexCombination_apply, hws] using congrFun hp i
    constructor
    · rintro ⟨x, hx, hs, hp⟩
      have hw : e.symm w = x := e.symm_apply_eq.mpr ((he x).mpr ⟨hs, hp⟩).symm
      simpa only [w, hw] using hx
    · intro hx
      obtain ⟨hs, hp⟩ := (he (e.symm w)).mp (e.apply_symm_apply w)
      exact ⟨e.symm w, hx, hs, hp⟩
  exact ((addLevel m).subtypeEquiv h).trans (coneSliceEquivLevels v hA m).symm

theorem hStar_simplex_coeff (v : Vertices d → ZPoint d)
    (hv : AffineIndependent ℝ (castVector ∘ v)) (j : ℕ) :
    coeff j (hStar d (ehrhart (simplexHull v))) =
      (Nat.card {g : Group (liftVertices v) // height (liftVertices v) g = j} : ℤ) := by
  have hA := lift_det_ne_zero v hv
  have := finite_group (liftVertices v) hA
  let := Fintype.ofFinite (Group (liftVertices v))
  have he : ehrhart (simplexHull v) =
      fun m => Nat.card (ConeSlice (liftVertices v) hA m) :=
    funext fun m => Nat.card_congr (dilateEquivConeSlice v hA m)
  rw [he]
  exact hStar_cone_coeff (liftVertices v) hA (liftVertices_zero v) j

end D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup
