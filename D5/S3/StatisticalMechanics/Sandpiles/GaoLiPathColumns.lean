/- GID: D5/S3/StatisticalMechanics/Sandpiles/GaoLiPathColumns
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Sandpiles/GaoLiPathColumns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Block, mathlib/module/Mathlib.LinearAlgebra.Matrix.NonsingularInverse]
   utility: none
   digest: Shifted unimodular minors and the integral image of the closed path block. -/
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiStrongPathBridge
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Matrix
open Finset Matrix

namespace GaoLiStrongPath

/-- The closed adjacency matrix of one path. -/
def pathBlock (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun x y => if |(x.val : ℤ) - y.val| ≤ 1 then 1 else 0

theorem mem_closedPath_iff {n : ℕ} (x y : Fin n) :
    y ∈ closedPath x ↔ |(x.val : ℤ) - y.val| ≤ 1 := by
  simp only [closedPath, mem_insert, SimpleGraph.mem_neighborFinset,
    SimpleGraph.pathGraph_adj, Fin.ext_iff, abs_le]
  omega

theorem pathBlock_mulVec {n : ℕ} (f : Fin n → ℤ) (x : Fin n) :
    (pathBlock n *ᵥ f) x = ∑ y ∈ closedPath x, f y := by
  classical
  simp only [Matrix.mulVec, dotProduct, pathBlock, ite_mul, one_mul,
    zero_mul, ← mem_closedPath_iff]
  rw [← Finset.sum_filter]
  congr 1
  ext y
  simp

theorem pathBlock_symmetric (n : ℕ) : (pathBlock n)ᵀ = pathBlock n := by
  ext x y
  simp only [Matrix.transpose_apply, pathBlock, abs_le]
  simp only [show ((-1 : ℤ) ≤ (y.val : ℤ) - x.val ∧ (y.val : ℤ) - x.val ≤ 1) ↔
      (-1 ≤ (x.val : ℤ) - y.val ∧ (x.val : ℤ) - y.val ≤ 1) by omega]

/-- Removing the last row and first column gives a unit lower triangular minor. -/
theorem shiftedPathMinor_det (n : ℕ) :
    ((pathBlock (n + 1)).submatrix Fin.castSucc Fin.succ).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · apply Finset.prod_eq_one
    intro x _
    simp [pathBlock]
  · intro x y h
    have hxy : x.val < y.val := h
    simp only [Matrix.submatrix_apply, pathBlock, Fin.val_castSucc, Fin.val_succ,
      abs_le, ite_eq_right_iff]
    intro hdist
    omega

private def extendAfterZero {n : ℕ} (f : Fin n → ℤ) : Fin (n + 1) → ℤ :=
  Fin.cons 0 f

theorem pathBlock_solve_except_last {n : ℕ} (y : Fin (n + 1) → ℤ) :
    ∃ f : Fin (n + 1) → ℤ, f 0 = 0 ∧
      ∀ x : Fin n, (pathBlock (n + 1) *ᵥ f) x.castSucc = y x.castSucc := by
  let B := (pathBlock (n + 1)).submatrix Fin.castSucc Fin.succ
  have hd : IsUnit B.det := by rw [shiftedPathMinor_det]; exact isUnit_one
  obtain ⟨f, hf⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    ((B.isUnit_iff_isUnit_det).mpr hd)) (y ∘ Fin.castSucc)
  refine ⟨extendAfterZero f, rfl, fun x => ?_⟩
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  simpa [extendAfterZero, B, Matrix.mulVec, dotProduct] using congrFun hf x

/-- The periodic solution of the first rows, normalized to start with one. -/
def pathKernelEntry (x : ℕ) : ℤ :=
  if x % 3 = 0 then 1 else if x % 3 = 1 then -1 else 0

abbrev pathKernelVector (n : ℕ) : Fin n → ℤ :=
  fun x => pathKernelEntry x.val

private theorem pathKernelEntry_triple (x : ℕ) :
    pathKernelEntry x + pathKernelEntry (x + 1) + pathKernelEntry (x + 2) = 0 := by
  unfold pathKernelEntry
  split_ifs <;> omega

private theorem closedPath_sum {n : ℕ} (f : Fin n → ℤ) (x : Fin n) :
    ∑ y ∈ closedPath x, f y =
      f x + (if h : 0 < x.val then f ⟨x.val - 1, by omega⟩ else 0) +
        (if h : x.val + 1 < n then f ⟨x.val + 1, h⟩ else 0) := by
  rw [closedPath, sum_insert (by simp), path_neighbors]
  split_ifs <;> simp [Finset.sum_insert, Fin.ext_iff, add_assoc]

/-- Only the last row of the periodic vector can survive closed adjacency. -/
theorem pathBlock_mulVec_periodic (n : ℕ) (hn : 1 ≤ n) (x : Fin (n + 1)) :
    (pathBlock (n + 1) *ᵥ pathKernelVector (n + 1)) x =
      if x = Fin.last n then pathKernelEntry (n - 1) + pathKernelEntry n else 0 := by
  rw [pathBlock_mulVec, closedPath_sum]
  by_cases hx : x = Fin.last n
  · subst x
    simp [show 0 < n by omega, pathKernelVector, add_comm]
  · have ht : x.val + 1 < n + 1 := by simp [Fin.ext_iff] at hx; omega
    by_cases hz : 0 < x.val
    · have hs := pathKernelEntry_triple (x.val - 1)
      rw [show x.val - 1 + 1 = x.val by omega,
        show x.val - 1 + 2 = x.val + 1 by omega] at hs
      simp [hx, hz, ht]
      linarith only [hs]
    · have hzero : x.val = 0 := by omega
      simp [hx, hzero, pathKernelEntry, show 0 < n by omega]

theorem pathBlock_periodic_kernel {n : ℕ} (hn : 1 ≤ n) (h : (n + 1) % 3 = 2) :
    pathBlock (n + 1) *ᵥ pathKernelVector (n + 1) = 0 := by
  ext x
  rw [pathBlock_mulVec_periodic n hn]
  have h₀ : (n - 1) % 3 = 0 := by omega
  have h₁ : n % 3 = 1 := by omega
  simp [pathKernelEntry, h₀, h₁]

/-- In the nonsingular widths the last row is solved by the periodic vector. -/
theorem pathBlock_surjective {n : ℕ} (hn : 1 ≤ n) (h : (n + 1) % 3 ≠ 2) :
    Function.Surjective (pathBlock (n + 1)).mulVec := by
  intro y
  obtain ⟨f, _, hf⟩ := pathBlock_solve_except_last y
  let ε := pathKernelEntry (n - 1) + pathKernelEntry n
  have he : ε * ε = 1 := by
    dsimp [ε, pathKernelEntry]
    split_ifs <;> omega
  let t := (y (Fin.last n) - (pathBlock (n + 1) *ᵥ f) (Fin.last n)) * ε
  refine ⟨f + t • pathKernelVector (n + 1), ?_⟩
  ext x
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    zsmul_eq_mul, pathBlock_mulVec_periodic n hn]
  refine Fin.lastCases ?_ (fun a => ?_) x
  · simp only [ite_true]
    change _ + t * ε = _
    dsimp [t]
    rw [mul_assoc, he, mul_one]
    ring
  · rw [ite_eq_right (Fin.castSucc_ne_last a), mul_zero, add_zero, hf]

/-- The integer image is the primitive orthogonal lattice in the singular widths. -/
theorem pathBlock_mem_range_iff {n : ℕ} (hn : 1 ≤ n) (h : (n + 1) % 3 = 2)
    (y : Fin (n + 1) → ℤ) :
    y ∈ LinearMap.range (pathBlock (n + 1)).mulVecLin ↔
      pathKernelVector (n + 1) ⬝ᵥ y = 0 := by
  have orthogonal (f : Fin (n + 1) → ℤ) :
      pathKernelVector (n + 1) ⬝ᵥ (pathBlock (n + 1) *ᵥ f) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, pathBlock_symmetric,
      pathBlock_periodic_kernel hn h, dotProduct_zero]
  constructor
  · rintro ⟨f, rfl⟩
    exact orthogonal f
  · intro hy
    obtain ⟨f, _, hf⟩ := pathBlock_solve_except_last y
    refine ⟨f, ?_⟩
    have hh := orthogonal f
    rw [dotProduct, Fin.sum_univ_castSucc] at hh hy
    have h₁ : n % 3 = 1 := by omega
    have hr : pathKernelVector (n + 1) (Fin.last n) = -1 := by
      simp [pathKernelEntry, h₁]
    rw [hr, neg_one_mul] at hh hy
    have hs : (∑ a : Fin n, pathKernelVector (n + 1) a.castSucc *
          (pathBlock (n + 1) *ᵥ f) a.castSucc) =
        ∑ a : Fin n, pathKernelVector (n + 1) a.castSucc * y a.castSucc := by
      simp_rw [hf]
    rw [hs] at hh
    have hlast : (pathBlock (n + 1) *ᵥ f) (Fin.last n) = y (Fin.last n) := by omega
    ext x
    exact Fin.lastCases hlast hf x

end GaoLiStrongPath
