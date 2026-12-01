/- GID: D5/S3/Quantum/Measurement/UniformCertification/SingletAction
   generality: I
   mirror-B: D5/B/S3/Quantum/Measurement/UniformCertification/SingletAction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every common unitary fixes densities formed from the five six-qubit singlet columns. -/

import D5.S3.Quantum.Measurement.UniformCertification.UniformBorn
import D5.S3.Quantum.Algebra.Unitary.TensorSquareSinglet
import Mathlib.Algebra.Star.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.UniformCertification

open Matrix BigOperators
open scoped Matrix ComplexOrder Kronecker

noncomputable section

private def matchingOrder : Fin 5 → Fin 6 → Fin 6 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 1, 2, 5, 3, 4], ![0, 3, 1, 2, 4, 5],
    ![0, 5, 1, 2, 3, 4], ![0, 5, 1, 4, 2, 3]]

/-- The ordered pairs of sites in each of the five singlet products. -/
def matching (m : Fin 5) (p : Fin 3) (s : Fin 2) : Fin 6 :=
  matchingOrder m ⟨2 * p.val + s.val, by omega⟩

/-- The rational matrix whose columns are products of three unnormalized singlets. -/
def singletColumns : Matrix (Bits 6) (Fin 5) ℚ :=
  of fun b m =>
    ∏ p : Fin 3, ((b (matching m p 0)).val - (b (matching m p 1)).val : ℚ)

/-- Complex embedding of the rational singlet columns. -/
noncomputable def columns : Matrix (Bits 6) (Fin 5) ℂ := singletColumns.map (algebraMap ℚ ℂ)

private def matchingEquiv (m : Fin 5) : (Fin 3 × Fin 2) ≃ Fin 6 :=
  finProdFinEquiv.trans (Equiv.ofBijective
    (fun a : Fin 6 => matching m (finProdFinEquiv.symm a : Fin 3 × Fin 2).1
      (finProdFinEquiv.symm a : Fin 3 × Fin 2).2) (by
    apply Finite.injective_iff_bijective.mp
    have h : ∀ m : Fin 5, ∀ a b : Fin 6,
        (matching m (finProdFinEquiv.symm a : Fin 3 × Fin 2).1
            (finProdFinEquiv.symm a : Fin 3 × Fin 2).2 =
          matching m (finProdFinEquiv.symm b : Fin 3 × Fin 2).1
            (finProdFinEquiv.symm b : Fin 3 × Fin 2).2) → a = b := by
      decide +kernel
    exact h m))

private lemma matchingEquiv_apply (m : Fin 5) (x : Fin 3 × Fin 2) :
    matchingEquiv m x = matching m x.1 x.2 := by
  simp [matchingEquiv]

private def pairAmplitude (i j : Fin 2) : ℂ := (i.val : ℂ) - (j.val : ℂ)

private theorem pair_action (U : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ∑ a : Fin 2 × Fin 2, U i a.1 * U j a.2 * pairAmplitude a.1 a.2 =
      U.det * pairAmplitude i j := by
  let ω := D5.S3.Quantum.Algebra.Unitary.TensorSquareSinglet.singlet
  have hω (a b : Fin 2) : ω (a, b) = -pairAmplitude a b := by
    fin_cases a <;> fin_cases b <;> norm_num
      [ω, D5.S3.Quantum.Algebra.Unitary.TensorSquareSinglet.singlet, pairAmplitude]
  have h :=
    congrArg (fun z : EuclideanSpace ℂ (Fin 2 × Fin 2) => z (i, j))
      (D5.S3.Quantum.Algebra.Unitary.TensorSquareSinglet.singlet_invariant_subspaces.2.2.2.1 U)
  simpa [ω, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, hω, mul_neg,
    Finset.sum_neg_distrib] using h

private theorem columns_apply (b : Bits 6) (m : Fin 5) :
    columns b m = ∏ p : Fin 3, pairAmplitude (b (matching m p 0)) (b (matching m p 1)) := by
  simp [columns, singletColumns, pairAmplitude]

/-- Three paired singlets transform by the cube of the determinant. -/
theorem parallel_columns (U : Matrix (Fin 2) (Fin 2) ℂ) :
    parallel 6 U * columns = U.det ^ 3 • columns := by
  ext b m
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, columns_apply]
  let e := matchingEquiv m
  let pack : (Fin 3 → Fin 2 × Fin 2) ≃ Bits 6 :=
    { toFun := fun x a => if (e.symm a).2 = 0 then (x (e.symm a).1).1 else (x (e.symm a).1).2
      invFun := fun c p => (c (e (p, 0)), c (e (p, 1)))
      left_inv := by intro x; funext p; simp
      right_inv := by
        intro c
        funext a
        obtain ⟨⟨p, s⟩, rfl⟩ := e.surjective a
        fin_cases s <;> simp }
  have hpack0 (x : Fin 3 → Fin 2 × Fin 2) (p : Fin 3) :
      pack x (matching m p 0) = (x p).1 := by
    rw [← matchingEquiv_apply m (p, 0)]
    change pack x (e (p, 0)) = _
    simp [pack]
  have hpack1 (x : Fin 3 → Fin 2 × Fin 2) (p : Fin 3) :
      pack x (matching m p 1) = (x p).2 := by
    rw [← matchingEquiv_apply m (p, 1)]
    change pack x (e (p, 1)) = _
    simp [pack]
  rw [← Equiv.sum_comp pack]
  simp only [columns_apply, parallel, Matrix.of_apply]
  have split (x : Fin 3 → Fin 2 × Fin 2) :
      (∏ j : Fin 6, U (b j) (pack x j)) =
        ∏ p : Fin 3, U (b (matching m p 0)) (x p).1 * U (b (matching m p 1)) (x p).2 := by
    rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro p _
    rw [Fin.prod_univ_two]
    simp only [e, matchingEquiv_apply, hpack0, hpack1]
  simp_rw [split, hpack0, hpack1, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin 3 => Fin 2 × Fin 2)
    (fun p a => U (b (matching m p 0)) a.1 * U (b (matching m p 1)) a.2 *
      pairAmplitude a.1 a.2)]
  simp_rw [pair_action, Finset.prod_mul_distrib]
  simp

/-- A density expressed by a matrix on the five columns is fixed by every uniform unitary. -/
theorem parallel_conjugate (U : Matrix (Fin 2) (Fin 2) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (A : Matrix (Fin 5) (Fin 5) ℂ) :
    parallel 6 U * (columns * A * columnsᴴ) * (parallel 6 U)ᴴ = columns * A * columnsᴴ := by
  have hdet := (Unitary.mem_iff.mp (Matrix.det_of_mem_unitary hU)).2
  have hpow : U.det ^ 3 * star (U.det ^ 3) = 1 := by
    rw [star_pow, ← mul_pow, hdet, one_pow]
  calc
    _ = (parallel 6 U * columns) * A * (parallel 6 U * columns)ᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
      rw [parallel_columns, Matrix.conjTranspose_smul]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (star _), hpow, one_smul]

end

end D5.S3.Quantum.Measurement.UniformCertification
