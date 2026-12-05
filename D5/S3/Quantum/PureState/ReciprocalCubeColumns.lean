import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic
open Polynomial
open scoped BigOperators
namespace CubeReciprocal
noncomputable section
variable (r : Fin 8 → ℂ)
def cofactor (i : Fin 8) : ℂ[X] := ∏ j ∈ Finset.univ.erase i, (X - C (r j))
def octic : ℂ[X] := ∏ j, (X - C (r j))
def col (i : Fin 8) : ℂ[X] := C 7 * cofactor r i - (X - C (r i)) * derivative (cofactor r i)
private theorem factor (i : Fin 8) : (X - C (r i)) * cofactor r i = octic r := by
  exact Finset.mul_prod_erase Finset.univ (fun j => (X : ℂ[X]) - C (r j)) (Finset.mem_univ i)
private theorem primesum : derivative (octic r) = ∑ i, cofactor r i := by
  simp [octic, derivative_prod_finset, cofactor]
private theorem eval_cofactor (i j : Fin 8) (hne : j ≠ i) : (cofactor r i).eval (r j) = 0 := by
  simp only [cofactor, eval_prod, eval_sub, eval_X, eval_C]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩) (sub_self _)
private theorem self_ne (hr : Function.Injective r) (j : Fin 8) : (cofactor r j).eval (r j) ≠ 0 := by
  simp only [cofactor, eval_prod, eval_sub, eval_X, eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr (fun eq => (Finset.ne_of_mem_erase hi) (hr eq).symm)
private theorem col_form (i : Fin 8) : col r i = C 8 * cofactor r i - derivative (octic r) := by
  rw [← factor r i, derivative_mul]
  simp only [col, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  norm_num [map_ofNat]
  ring
private theorem eval_col (i j : Fin 8) :
  (col r i).eval (r j) = (if i = j then 7 else -1) * (cofactor r j).eval (r j) := by
  rw [col_form, primesum]
  simp only [eval_sub, eval_mul, eval_C, eval_finsetSum]
  rw [Finset.sum_eq_single j]
  · split_ifs with h
    · subst i; ring
    · rw [eval_cofactor r i j (Ne.symm h)]; ring
  · intro b _ hb; exact eval_cofactor r b j (Ne.symm hb)
  · simp

theorem deleted_columns (hr : Function.Injective r) (omitted : Fin 8) :
    LinearIndependent ℂ (fun i : {j : Fin 8 // j ≠ omitted} => col r i.val) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  let value (j : Fin 8) : ℂ := (cofactor r j).eval (r j)
  have hv (j : Fin 8) : value j ≠ 0 := self_ne r hr j
  have heval (j : Fin 8) : ∑ k, a k * (if k.val = j then (7 : ℂ) else -1) = 0 := by
    have h := congrArg (Polynomial.eval (r j)) ha
    simp only [eval_finsetSum, eval_smul, smul_eq_mul, eval_col, eval_zero] at h
    apply (mul_eq_zero.mp ?_).resolve_right (hv j)
    rw [Finset.sum_mul]
    simpa only [value, mul_assoc] using h
  have hsum : ∑ k, a k = 0 := by
    have h := heval omitted
    simpa [fun k : {j : Fin 8 // j ≠ omitted} => k.property] using h
  have hi := heval i.val
  have eq (k : {j : Fin 8 // j ≠ omitted}) :
      a k * (if k.val = i.val then (7 : ℂ) else -1) = (if k = i then 8*a k else 0) - a k := by
    by_cases h : k = i
    · subst k; simp; ring
    · have hn : k.val ≠ i.val := fun e => h (Subtype.ext e)
      simp [h, hn]
  simp_rw [eq] at hi
  rw [Finset.sum_sub_distrib, hsum] at hi
  simpa using hi
end
end CubeReciprocal
#print axioms CubeReciprocal.deleted_columns
