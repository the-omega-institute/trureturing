import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic
namespace NativeSlotVariance
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mean (p : ι → ℝ) (x : ι → E) := ∑ i, p i • x i

theorem variance (p : ι → ℝ) (x : ι → E) (s : ∑ i, p i = 1) :
    ∑ i, p i * ∑ j, p j * ‖x i-x j‖^2 =
      2*((∑ i, p i * ‖x i‖^2) - ‖mean p x‖^2) := by
  have a (i : ι) : ∑ j, p j * ‖x i-x j‖^2 =
      ‖x i‖^2 - 2*⟪x i,mean p x⟫ + ∑ j, p j * ‖x j‖^2 := by
    simp_rw [norm_sub_sq_real,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    unfold mean
    rw [← sum_mul,s,one_mul,inner_sum,mul_sum]
    simp only [real_inner_smul_right]
    congr 2
    apply sum_congr rfl
    intro j _
    ring
  simp_rw [a,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [← sum_mul,s,one_mul]
  have b : ∑ i, p i * (2*⟪x i,mean p x⟫) = 2*‖mean p x‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold mean
    rw [sum_inner,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [real_inner_smul_left]
    ring
  rw [b]
  ring

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def dual (p : ι → ℝ) (y : ι → F) (r : ι → ℝ) :=
  (∑ i, p i * (‖y i‖^2 - r i)) - ‖mean p y‖^2

theorem certificate (x : ι → E) (y : ι → F) (K : ℝ) (k : 0 ≤ K)
    (h : ∀ i j, ‖y i-y j‖^2 ≤ K*‖x i-x j‖^2)
    (p : ι → ℝ) (b : ∀ i, 0 ≤ p i) (s : ∑ i, p i = 1) :
    dual p y (fun i => K*‖x i‖^2) ≤ 0 := by
  have a : (∑ i, p i * ∑ j, p j * ‖y i-y j‖^2) ≤
      K*(∑ i, p i * ∑ j, p j * ‖x i-x j‖^2) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm K]
    apply mul_le_mul_of_nonneg_left _ (b i)
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [mul_left_comm K]
    exact mul_le_mul_of_nonneg_left (h i j) (b j)
  rw [variance p y s,variance p x s] at a
  unfold dual
  simp only [mul_sub,sum_sub_distrib,show ∀ i, p i*(K*‖x i‖^2) = K*(p i*‖x i‖^2)
    by intro i; ring,← mul_sum]
  nlinarith [mul_nonneg k (sq_nonneg ‖mean p x‖)]

#print axioms certificate
#print axioms variance
end
end NativeSlotVariance
