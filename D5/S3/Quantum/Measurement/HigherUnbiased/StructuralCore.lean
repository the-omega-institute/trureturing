/- GID: D5/S3/Quantum/Measurement/HigherUnbiased/StructuralCore
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/HigherUnbiased/StructuralCore
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Analysis.Matrix.Spectrum, mathlib/module/Mathlib.Algebra.Polynomial.Div]
   utility: none
   digest: Native centered finite difference, Hermitian cycle residual, positive trace-square and Appell cores of the all-order algebraic/spectral unbiased measurement equivalence. -/

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix Polynomial
open scoped BigOperators
noncomputable section
namespace D5.S3.Quantum.Measurement.HigherUnbiased.StructuralCore

/-- Substitution into a nonconstant polynomial is injective. -/
theorem comp_injective_nonconstant (p : ℂ[X]) (hp : 0 < p.natDegree) :
    Function.Injective (fun q : ℂ[X] => q.comp p) := by
  intro a b h
  change a.comp p = b.comp p at h
  have hz : (a-b).comp p=0 := by rw [sub_comp,h,sub_self]
  rcases comp_eq_zero_iff.mp hz with ha | ⟨_,hc⟩
  · exact sub_eq_zero.mp ha
  · rw [hc,natDegree_C] at hp
    omega

/-- The full-cycle residual is zero if its Hermitian characteristic polynomial
matches the zero matrix after the actual nonconstant scalar substitution. -/
theorem hermitian_cycle_residual_zero {r : ℕ} (C : Matrix (Fin r) (Fin r) ℂ)
    (hC : IsHermitian C) (p : ℂ[X]) (hp : 0<p.natDegree)
    (h : C.charpoly.comp p = p^r) : C=0 := by
  have ht : C.charpoly = (0 : Matrix (Fin r) (Fin r) ℂ).charpoly := by
    apply comp_injective_nonconstant p hp
    change C.charpoly.comp p = (0 : Matrix (Fin r) (Fin r) ℂ).charpoly.comp p
    rw [h, Matrix.charpoly_zero, Fintype.card_fin, pow_comp, X_comp]
  have hzero : (0 : Matrix (Fin r) (Fin r) ℂ).IsHermitian := Matrix.isHermitian_zero
  have he := (hC.eigenvalues_eq_eigenvalues_iff hzero).2 ht
  have hz : hzero.eigenvalues = 0 := hzero.eigenvalues_eq_zero_iff.2 rfl
  exact hC.eigenvalues_eq_zero_iff.mp (he.trans hz)

/-- Ordinary forward differences of a sequence of polynomials. -/
def iterDiff (f : ℕ → ℚ[X]) : ℕ → ℕ → ℚ[X]
  | 0 => f
  | a+1 => fun s => iterDiff f a (s+1) - iterDiff f a s

theorem iterDiff_pow (A : ℚ[X]) (a s : ℕ) :
    iterDiff (fun s => A^s) a s = A^s*(A-1)^a := by
  induction a generalizing s with
  | zero => simp [iterDiff]
  | succ a ih =>
    change iterDiff (fun s => A^s) a (s+1) - iterDiff (fun s => A^s) a s = A^s*(A-1)^(a+1)
    rw [ih,ih,pow_succ,pow_succ]
    ring

/-- The absence of a linear term gives exactly the high forward-difference
vanishing used in the centered spectral moment proof. -/
theorem centered_coeff_diff_zero (A : ℚ[X]) (hA : (X:ℚ[X])^2 ∣ A-1)
    (a s m : ℕ) (hm : m<2*a) :
    (iterDiff (fun s => A^s) a s).coeff m=0 := by
  obtain ⟨B,hB⟩ := hA
  rw [iterDiff_pow,hB,mul_pow,←pow_mul]
  apply (X_pow_dvd_iff.mp ?_) m hm
  refine ⟨A^s*B^a,?_⟩
  ring

/-- Centered finite matrix words with an isolated uniformly averaged setting
vanish at that occurrence, without commuting the factors. -/
theorem singleton_setting_zero {ι : Type} [Fintype ι] {r : ℕ}
    (A : ι → Matrix (Fin r) (Fin r) ℂ)
    (hA : ∑ a, A a=0) (L R : Matrix (Fin r) (Fin r) ℂ) :
    (∑ a, L*A a*R)=0 := by
  rw [←Finset.sum_mul,←Finset.mul_sum,hA,mul_zero,zero_mul]

/-- Truncated exponential exp(z/n) through degree N. -/
def expTrunc (n N : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (N+1), monomial j (1/((n:ℚ)^j * (j.factorial:ℚ)))

theorem expTrunc_coeff (n N j : ℕ) (hj:j≤N) :
    (expTrunc n N).coeff j = 1/((n:ℚ)^j * (j.factorial:ℚ)) := by
  rw [expTrunc,finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hne
    simp [hne]
  · intro h
    exact (h (Finset.mem_range.mpr (by omega))).elim

/-- Literal normalized centered coefficient-generating kernel, exact through degree N. -/
def centeredKernel (n N : ℕ) : ℚ[X] := expTrunc n N * (1 - C (1/(n:ℚ))*X)

theorem centeredKernel_zero_linear (n N : ℕ) (hN : 1≤N) :
    (X:ℚ[X])^2 ∣ centeredKernel n N - 1 := by
  have heq : centeredKernel n N = expTrunc n N-C (1/(n:ℚ))*(X*expTrunc n N) := by
    unfold centeredKernel
    ring
  apply X_pow_dvd_iff.mpr
  intro j hj
  have hj' : j=0 ∨ j=1 := by omega
  rcases hj' with rfl | rfl
  · rw [heq,coeff_sub,coeff_sub,coeff_C_mul,coeff_X_mul_zero,expTrunc_coeff n N 0 (by omega)]
    simp
  · rw [heq,coeff_sub,coeff_sub,coeff_C_mul,coeff_X_mul,expTrunc_coeff n N 1 hN,
      expTrunc_coeff n N 0 (by omega)]
    simp [Polynomial.coeff_one]

theorem actual_centered_coeff_diff_zero (n N a s m : ℕ) (hN:1≤N) (hm:m<2*a) :
    (iterDiff (fun s => centeredKernel n N^s) a s).coeff m=0 :=
  centered_coeff_diff_zero _ (centeredKernel_zero_linear n N hN) a s m hm

theorem trace_gram_re {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    (Matrix.trace (A.conjTranspose * A)).re = ∑ i, ∑ j, Complex.normSq (A j i) := by
  rw [Matrix.trace,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ((A.conjTranspose*A) i i).re = _
  rw [Matrix.mul_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Matrix.conjTranspose_apply,Complex.mul_re,Complex.normSq_apply]

theorem average_gram_zero_pointwise {ι : Type} [Fintype ι] {r : ℕ}
    (A : ι → Matrix (Fin r) (Fin r) ℂ)
    (h : (∑ i, (Matrix.trace ((A i).conjTranspose * A i)).re) = 0) :
      ∀ i, A i=0 := by
  simp only [trace_gram_re] at h
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg (A i b a))).mp h
  intro i
  apply Matrix.ext
  intro a b
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ =>
    Finset.sum_nonneg fun y _ => Complex.normSq_nonneg (A i y x))).mp (h₁ i (Finset.mem_univ i))
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
    Complex.normSq_nonneg (A i y b))).mp (h₂ b (Finset.mem_univ b))
  exact Complex.normSq_eq_zero.mp (h₃ a (Finset.mem_univ a))

theorem average_hermitian_square_zero_pointwise {ι : Type} [Fintype ι] {r : ℕ}
    (A : ι → Matrix (Fin r) (Fin r) ℂ) (hA : ∀ i, (A i).IsHermitian)
    (h : (∑ i, (Matrix.trace ((A i)^2)).re) = 0) : ∀ i, A i=0 := by
  apply average_gram_zero_pointwise
  simpa only [fun i => (hA i).eq, pow_two] using h

/-- Literal padded μ-polynomial after shifting t=x+1. -/
def paddedCentered (n m : ℕ) : ℚ[X] :=
  ∑ j ∈ Finset.range (m+1),
    C (((-1:ℚ)^j) * (m.choose j:ℚ) * (n.descFactorial j:ℚ) / (n:ℚ)^j) * (X+1)^(m-j)

theorem paddedCentered_appell (n m : ℕ) :
    (paddedCentered n (m+1)).derivative = C (m+1:ℚ) * paddedCentered n m := by
  unfold paddedCentered
  rw [Finset.sum_range_succ]
  rw [Polynomial.derivative_add]
  have htop : (C (((-1:ℚ)^(m+1)) * ((m+1).choose (m+1):ℚ) *
      (n.descFactorial (m+1):ℚ) / (n:ℚ)^(m+1)) * (X+1)^(m+1-(m+1))).derivative = 0 := by simp
  rw [htop,add_zero,Polynomial.derivative_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j≤m := by have := Finset.mem_range.mp hj; omega
  have he : m+1-j-1 = m-j := by omega
  have hb := Nat.choose_mul_succ_eq m j
  have hbq : (m.choose j:ℚ) * (m+1:ℚ) =
      ((m+1).choose j:ℚ)*((m+1-j:ℕ):ℚ) := by exact_mod_cast hb
  simp only [Polynomial.derivative_C_mul,Polynomial.derivative_pow,Polynomial.derivative_add,
    Polynomial.derivative_X,Polynomial.derivative_one,add_zero,mul_one,he]
  simp only [←mul_assoc,←Polynomial.C_mul]
  apply congrArg (fun x : ℚ => C x * (X+1)^(m-j))
  calc
    _ = ((-1:ℚ)^j * (n.descFactorial j:ℚ) / (n:ℚ)^j) *
        (((m+1).choose j:ℚ) * ((m+1-j:ℕ):ℚ)) := by ring
    _ = ((-1:ℚ)^j * (n.descFactorial j:ℚ) / (n:ℚ)^j) *
        ((m.choose j:ℚ)*(m+1:ℚ)) := by rw [←hbq]
    _ = _ := by ring

end D5.S3.Quantum.Measurement.HigherUnbiased.StructuralCore
