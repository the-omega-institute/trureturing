/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/FiveCubePositiveGram
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.PosDef]
   utility: none
   digest: A sharp nonnegative Gram eigenvector cannot vanish on part of its connected block. -/

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Relation

namespace FiveCubePositiveGram

open scoped BigOperators Matrix

variable {ι : Type*} [Fintype ι] {K : Matrix ι ι ℝ} {μ : ℝ}

/-- Coordinatewise absolute value preserves the eigenvector equation at a PSD
upper bound for an entrywise nonnegative matrix. -/
theorem mulVec_abs_eq_smul [DecidableEq ι] (hK : ∀ i j, 0 ≤ K i j)
    (hPSD : (μ • (1 : Matrix ι ι ℝ) - K).PosSemidef)
    {x : ι → ℝ} (hx : K *ᵥ x = μ • x) :
    K *ᵥ (fun i => |x i|) = μ • (fun i => |x i|) := by
  let y : ι → ℝ := fun i => |x i|
  have hnorm : y ⬝ᵥ y = x ⬝ᵥ x := by
    simp only [y, dotProduct, abs_mul_abs_self]
  have hcomparison : x ⬝ᵥ (K *ᵥ x) ≤ y ⬝ᵥ (K *ᵥ y) := by
    simp only [y, dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    calc
      x i * (K i j * x j) = K i j * (x i * x j) := mul_left_comm _ _ _
      _ ≤ K i j * |x i * x j| := mul_le_mul_of_nonneg_left (le_abs_self _) (hK i j)
      _ = K i j * (|x i| * |x j|) := by rw [abs_mul]
      _ = |x i| * (K i j * |x j|) := mul_left_comm _ _ _
  have hxquad : x ⬝ᵥ (K *ᵥ x) = μ * (x ⬝ᵥ x) := by
    rw [hx, dotProduct_smul, smul_eq_mul]
  have hquad (z : ι → ℝ) :
      z ⬝ᵥ ((μ • (1 : Matrix ι ι ℝ) - K) *ᵥ z) =
        μ * (z ⬝ᵥ z) - z ⬝ᵥ (K *ᵥ z) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  have hupper : y ⬝ᵥ (K *ᵥ y) ≤ μ * (y ⬝ᵥ y) := by
    have h := hPSD.dotProduct_mulVec_nonneg y
    rw [star_trivial, hquad] at h
    exact sub_nonneg.mp h
  have htop : y ⬝ᵥ (K *ᵥ y) = μ * (y ⬝ᵥ y) := by
    refine le_antisymm hupper ?_
    rw [hnorm, ← hxquad]
    exact hcomparison
  have hzero : star y ⬝ᵥ ((μ • (1 : Matrix ι ι ℝ) - K) *ᵥ y) = 0 := by
    rw [star_trivial, hquad, htop, sub_self]
  have hker := hPSD.dotProduct_mulVec_zero_iff.mp hzero
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hker
  exact (sub_eq_zero.mp hker).symm

/-- A zero coordinate of a nonnegative eigenvector propagates along positive entries. -/
theorem eq_zero_of_pos_path_of_nonneg (hK : ∀ i j, 0 ≤ K i j)
    {x : ι → ℝ} (hxnonneg : ∀ k, 0 ≤ x k) (hx : K *ᵥ x = μ • x) {i j : ι}
    (hij : Relation.ReflTransGen (fun a b => 0 < K a b) i j) (hi : x i = 0) :
    x j = 0 := by
  induction hij with
  | refl => exact hi
  | @tail a b _ hab ha =>
    have hrow : (∑ k, K a k * x k) = 0 := by
      simpa only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, ha, smul_zero] using congrFun hx a
    have hterm : K a b * x b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (hK a k) (hxnonneg k))).mp hrow b (Finset.mem_univ b)
    exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hab)

variable [DecidableEq ι]

/-- At the PSD upper bound, zero propagation holds for signed eigenvectors as well. -/
theorem eq_zero_of_pos_path (hK : ∀ i j, 0 ≤ K i j)
    (hPSD : (μ • (1 : Matrix ι ι ℝ) - K).PosSemidef)
    {x : ι → ℝ} (hx : K *ᵥ x = μ • x) {i j : ι}
    (hij : Relation.ReflTransGen (fun a b => 0 < K a b) i j) (hi : x i = 0) :
    x j = 0 := by
  have habs : |x j| = 0 :=
    eq_zero_of_pos_path_of_nonneg hK (fun k => abs_nonneg (x k))
      (mulVec_abs_eq_smul hK hPSD hx) hij (by simpa only [hi, abs_zero])
  exact abs_eq_zero.mp habs

/-- An eigenspace at the PSD upper bound has dimension at most one on a block
reachable from one coordinate, since evaluation there is injective. -/
theorem finrank_eigenspace_le_one (hK : ∀ i j, 0 ≤ K i j)
    (hPSD : (μ • (1 : Matrix ι ι ℝ) - K).PosSemidef) (i : ι)
    (hreach : ∀ j, Relation.ReflTransGen (fun a b => 0 < K a b) i j) :
    Module.finrank ℝ (Module.End.eigenspace K.mulVecLin μ) ≤ 1 := by
  let evaluate : Module.End.eigenspace K.mulVecLin μ →ₗ[ℝ] ℝ :=
    (LinearMap.proj i : (ι → ℝ) →ₗ[ℝ] ℝ).domRestrict _
  have hinjective : Function.Injective evaluate := by
    apply (injective_iff_map_eq_zero evaluate).mpr
    intro x hxzero
    change (x : ι → ℝ) i = 0 at hxzero
    have hx : K *ᵥ (x : ι → ℝ) = μ • (x : ι → ℝ) := by
      simpa only [Matrix.mulVecLin_apply] using Module.End.mem_eigenspace_iff.mp x.property
    apply Subtype.ext
    change (x : ι → ℝ) = (0 : ι → ℝ)
    funext j
    exact eq_zero_of_pos_path hK hPSD hx (hreach j) hxzero
  simpa only [Module.finrank_self] using LinearMap.finrank_le_finrank_of_injective hinjective

end FiveCubePositiveGram
