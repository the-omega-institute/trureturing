/- GID: D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation
   generality: I
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.claim; result=D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.result; claim=D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.claim
   digest: An exact growth lower bound refutes Conjecture 2 for the three-season system. -/

/- admission_basis: escape-witness
   growth_witness_lower bounds the growth of the literal ordered product
   on the full positive period domain at the sink parameters (1, -1, 3).
   The lower bound enters result through order-closedness under convergence. -/

import D5.S3.Combinatorics.Graph.PerronFrobenius.MCMCSupplier.LinearAlgebra.Matrix.PerronFrobenius.Dominance
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Benaïm–Lobry–Sari–Strickler, arXiv:2407.07553v2, §3.2.2, equations (39)–(40)
and Conjecture 2. The lower bound uses the growth rates of the actual seasonal product.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Matrix Topology ENNReal

noncomputable section

namespace D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation

local notation "Mat" => Matrix (Fin 3) (Fin 3) ℝ

/-- The generator in the first third of the period. -/
def seasonOne (a b m : ℝ) : Mat := !![a - m, 0, 0; m, b, 0; 0, 0, b]

/-- The generator in the second third of the period. -/
def seasonTwo (a b m : ℝ) : Mat := !![b, 0, m; 0, b, 0; 0, 0, a - m]

/-- The generator in the last third of the period. -/
def seasonThree (a b m : ℝ) : Mat := !![b, 0, 0; 0, a - m, 0; 0, m, b]

/-- The chronological product acting on column states in system (39). -/
def monodromy (a b m T : ℝ) : Mat :=
  NormedSpace.exp ((T / 3) • seasonThree a b m) *
    NormedSpace.exp ((T / 3) • seasonTwo a b m) *
    NormedSpace.exp ((T / 3) • seasonOne a b m)

/-- Logarithm of the Perron root per unit of physical time. -/
def growth (a b m T : ℝ) : ℝ :=
  Real.log (spectralRadius ℂ ((monodromy a b m T).map (algebraMap ℝ ℂ))).toReal / T

/-- Conjecture 2. Each real infinity filter is eventually in the positive half-line. -/
def claim : Prop :=
  ∀ a b : ℝ, b ≤ a →
    (∀ T : ℝ, 0 < T → Tendsto (fun m => growth a b m T) atTop (𝓝 b)) ∧
    (∀ m : ℝ, 0 < m → Tendsto (growth a b m) atTop (𝓝 ((a + b - m) / 2)))

private theorem exp_shear (A P Q : Mat) (d : Fin 3 → ℝ)
    (hPQ : P * Q = 1) (hQP : Q * P = 1) (hA : A = P * diagonal d * Q) :
    NormedSpace.exp A = P * diagonal (fun i => Real.exp (d i)) * Q := by
  let U : Matˣ := ⟨P, Q, hPQ, hQP⟩
  change NormedSpace.exp A = (U : Mat) * diagonal (fun i => Real.exp (d i)) * (↑(U⁻¹) : Mat)
  rw [hA]
  change NormedSpace.exp ((U : Mat) * diagonal d * (↑(U⁻¹) : Mat)) = _
  rw [Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ]

private theorem exp_seasonOne_witness (h : ℝ) :
    NormedSpace.exp (h • seasonOne 1 (-1) 3) =
      Real.exp (-h) • !![Real.exp (-h), 0, 0; 3 * (1 - Real.exp (-h)), 1, 0; 0, 0, 1] := by
  let P : Mat := !![1, 0, 0; -3, 1, 0; 0, 0, 1]
  let Q : Mat := !![1, 0, 0; 3, 1, 0; 0, 0, 1]
  let d : Fin 3 → ℝ := ![-h + -h, -h, -h]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hA : h • seasonOne 1 (-1) 3 = P * diagonal d * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seasonOne, P, Q, d, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.vecMul_diagonal] <;> ring
  rw [exp_shear _ P Q d hPQ hQP hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Q, d, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal,
      Real.exp_add]
  ring

private theorem exp_seasonTwo_witness (h : ℝ) :
    NormedSpace.exp (h • seasonTwo 1 (-1) 3) =
      Real.exp (-h) • !![1, 0, 3 * (1 - Real.exp (-h)); 0, 1, 0; 0, 0, Real.exp (-h)] := by
  let P : Mat := !![1, 0, -3; 0, 1, 0; 0, 0, 1]
  let Q : Mat := !![1, 0, 3; 0, 1, 0; 0, 0, 1]
  let d : Fin 3 → ℝ := ![-h, -h, -h + -h]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hA : h • seasonTwo 1 (-1) 3 = P * diagonal d * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seasonTwo, P, Q, d, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.vecMul_diagonal] <;> ring
  rw [exp_shear _ P Q d hPQ hQP hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Q, d, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal,
      Real.exp_add]
  ring

private theorem exp_seasonThree_witness (h : ℝ) :
    NormedSpace.exp (h • seasonThree 1 (-1) 3) =
      Real.exp (-h) • !![1, 0, 0; 0, Real.exp (-h), 0; 0, 3 * (1 - Real.exp (-h)), 1] := by
  let P : Mat := !![1, 0, 0; 0, 1, 0; 0, -3, 1]
  let Q : Mat := !![1, 0, 0; 0, 1, 0; 0, 3, 1]
  let d : Fin 3 → ℝ := ![-h, -h + -h, -h]
  have hPQ : P * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hQP : Q * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [P, Q, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
  have hA : h • seasonThree 1 (-1) 3 = P * diagonal d * Q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [seasonThree, P, Q, d, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.vecMul_diagonal] <;> ring
  rw [exp_shear _ P Q d hPQ hQP hA]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, Q, d, Matrix.mul_apply, Fin.sum_univ_three, Matrix.vecMul_diagonal,
      Real.exp_add]
  ring

private def normalized (u v : ℝ) : Mat := !![u, 0, v; u * v, u, 0; v ^ 2, v, u]

private theorem monodromy_witness (T : ℝ) :
    monodromy 1 (-1) 3 T =
      Real.exp (-T) • normalized (Real.exp (-(T / 3))) (3 * (1 - Real.exp (-(T / 3)))) := by
  have hs : Real.exp (-(T / 3)) * Real.exp (-(T / 3)) * Real.exp (-(T / 3)) =
      Real.exp (-T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [monodromy, exp_seasonThree_witness, exp_seasonTwo_witness, exp_seasonOne_witness]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← mul_assoc, hs]
  apply congrArg (fun N : Mat => Real.exp (-T) • N)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [normalized, Matrix.mul_apply, Fin.sum_univ_three, pow_two]

/-- The dominant positive eigenvalue of a nonnegative irreducible matrix is its spectral radius. -/
private theorem perron_eigenpair {M : Mat} (hi : M.IsIrreducible) :
    ∃ r : ℝ, ∃ x : Fin 3 → ℝ, 0 < r ∧ (∀ i, 0 < x i) ∧ M *ᵥ x = r • x ∧
      spectralRadius ℂ (M.map (algebraMap ℝ ℂ)) = ENNReal.ofReal r := by
  obtain ⟨r, x, hr, hx, he, hroot⟩ :=
    Matrix.perron_root_eq_positive_eigenvalue hi hi.nonneg
  let z : Fin 3 → ℂ := fun i => (x i : ℂ)
  have hz : z ≠ 0 := by
    intro hz
    have hzero : (x 0 : ℂ) = 0 := congrFun hz 0
    exact (ne_of_gt (hx 0)) (by exact_mod_cast hzero)
  have hez : M.map (algebraMap ℝ ℂ) *ᵥ z = (r : ℂ) • z := by
    ext i
    have hxi : (M *ᵥ x) i = r * x i := by simpa using congrFun he i
    simpa [z, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply] using
      congrArg (fun a : ℝ => (a : ℂ)) hxi
  have hmem := Matrix.mem_spectrum_of_eigenvalue hz hez
  refine ⟨r, x, hr, hx, he, ?_⟩
  rw [spectralRadius_eq_of_unital]
  apply le_antisymm
  · refine iSup₂_le fun μ hμ => ?_
    have hdom := Matrix.eigenvalue_abs_le_perron_root hi hi.nonneg hμ
    rw [hroot] at hdom
    simpa only [← coe_nnnorm, ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hdom
  · have hnorm : (‖(r : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal r := by
      simp [Complex.nnnorm_real, Real.nnnorm_of_nonneg hr.le, ENNReal.ofReal_eq_coe_nnreal hr.le]
    rw [← hnorm]
    exact le_iSup_of_le (r : ℂ) (le_iSup_of_le hmem le_rfl)

private theorem growth_witness_lower (T : ℝ) (hT : 0 < T) :
    -1 ≤ growth 1 (-1) 3 T := by
  let u := Real.exp (-(T / 3))
  let v := 3 * (1 - u)
  let q := Real.exp (-T)
  let M := monodromy 1 (-1) 3 T
  have hM : M = q • normalized u v := monodromy_witness T
  have hu : 0 < u := Real.exp_pos _
  have hu₁ : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hv : 0 < v := by dsimp [v]; linarith
  have hq : 0 < q := Real.exp_pos _
  have hn : ∀ i j, 0 ≤ M i j := by
    rw [hM]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [normalized, Matrix.smul_apply, smul_eq_mul] <;> positivity
  have hi : M.IsIrreducible := (Matrix.isIrreducible_iff_exists_pow_pos hn).mpr (by
    intro i j
    refine ⟨2, by decide, ?_⟩
    rw [hM, pow_two]
    fin_cases i <;> fin_cases j <;>
      simp [normalized, Matrix.mul_apply, Fin.sum_univ_three, smul_eq_mul] <;>
      first | positivity | exact ⟨hq.ne', hv.ne'⟩ | exact ⟨hq.ne', hu.ne'⟩)
  have hc : ∀ j, q ≤ ∑ i, M i j := by
    rw [hM]
    have huv : 1 ≤ u + v := by dsimp [v]; linarith
    have hvv : v ≤ u * v + v ^ 2 := by nlinarith [mul_nonneg hv.le (sub_nonneg.mpr huv)]
    intro j
    fin_cases j <;>
      simp [normalized, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul] <;>
      nlinarith [mul_nonneg hq.le (sub_nonneg.mpr huv), mul_nonneg hq.le (sub_nonneg.mpr hvv)]
  obtain ⟨r, x, hr, hx, he, hrad⟩ := perron_eigenpair hi
  have hsum : 0 < ∑ j, x j := Finset.sum_pos (fun j _ => hx j) Finset.univ_nonempty
  have hweighted : q * (∑ j, x j) ≤ r * ∑ j, x j := calc
    q * (∑ j, x j) = ∑ j, q * x j := Finset.mul_sum _ _ _
    _ ≤ ∑ j, (∑ i, M i j) * x j :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (hx j).le
    _ = ∑ i, (M *ᵥ x) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm
    _ = r * ∑ j, x j := by rw [he, Finset.mul_sum]; rfl
  have hqr : q ≤ r := le_of_mul_le_mul_right hweighted hsum
  have hlog := Real.log_le_log hq hqr
  change Real.log (Real.exp (-T)) ≤ Real.log r at hlog
  rw [Real.log_exp] at hlog
  rw [growth, hrad, ENNReal.toReal_ofReal hr.le]
  exact (le_div_iff₀ hT).2 (by linarith)

/-- At the sink parameters `(1, -1, 3)`, the long-period prediction is strictly
below the growth rate at every positive period. -/
theorem result : ¬ claim := by
  intro h
  have hlim := (h 1 (-1) (by norm_num)).2 3 (by norm_num)
  have hlower : (-1 : ℝ) ≤ (1 + (-1) - 3) / 2 :=
    ge_of_tendsto hlim ((eventually_gt_atTop (0 : ℝ)).mono growth_witness_lower)
  norm_num at hlower

end D5.S3.LinearAlgebra.Matrix.BlssThreeSeasonRefutation
