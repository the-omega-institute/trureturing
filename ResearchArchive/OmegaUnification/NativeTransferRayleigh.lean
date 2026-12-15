import NativeTransferBudget
namespace NativeTransferRayleigh
open NativeTransferBudget Finset
noncomputable section

def edge (v : ℕ → ℝ) (i : Fin 16) :=
  (v (triple i).1 + 2*v (triple i).2.1)^2

def coeff (t : ℝ) (v w : ℕ → ℝ) (i : Fin 16) :=
  if i.val < 6 then t*edge v i else edge w i

def left (x : Fin 16 → ℝ) (v : ℕ → ℝ) :=
  (∑ i ∈ range 4, v i)^2 + ∑ i : Fin 16, if i.val < 6 then edge v i / x i else 0

def right (x : Fin 16 → ℝ) (w : ℕ → ℝ) :=
  (∑ i ∈ range 5, w i)^2 + ∑ i : Fin 16, if i.val < 6 then 0 else edge w i / x i

theorem combine (t : ℝ) (v w : ℕ → ℝ) (x : Fin 16 → ℝ) :
    t * left x v + right x w =
    t * (∑ i ∈ range 4, v i)^2 + (∑ i ∈ range 5, w i)^2 +
      ∑ i, coeff t v w i / x i := by
  unfold left right
  rw [mul_add,mul_sum]
  have h (i : Fin 16) :
      t*(if i.val < 6 then edge v i / x i else 0) +
      (if i.val < 6 then 0 else edge w i / x i) = coeff t v w i / x i := by
    unfold coeff
    split <;> ring
  simp_rw [← h]
  rw [sum_add_distrib]
  ring

theorem unique (s a b A B t L : ℝ) (u : Fin 4 → ℝ) (v w : ℕ → ℝ)
    (hs : 0 < s) (hu : ∀ j, 0 ≤ u j) (ht : 0 < t)
    (hv : ∀ i, 0 < v i) (hw : ∀ i, 0 < w i)
    (hx : ∀ i, 0 < budget s 0 a b i) (hy : ∀ i, 0 < budget s u A B i)
    (hd : ∀ j : Fin 4, 0 < grad s (coeff t v w) (budget s 0 a b) j.val)
    (h4 : grad s (coeff t v w) (budget s 0 a b) 4 = 0)
    (h5 : grad s (coeff t v w) (budget s 0 a b) 5 = 0)
    (e4 : left (budget s 0 a b) v = L * ∑ i ∈ range 4, v i ^ 2)
    (e5 : right (budget s 0 a b) w = L * ∑ i ∈ range 5, w i ^ 2)
    (b4 : ∀ z, left (budget s u A B) z ≤ L * ∑ i ∈ range 4, z i ^ 2)
    (b5 : ∀ z, right (budget s u A B) z ≤ L * ∑ i ∈ range 5, z i ^ 2) :
    (∀ j, u j = 0) ∧ A = a ∧ B = b := by
  have hc (i : Fin 16) : 0 < coeff t v w i := by
    unfold coeff edge
    split
    · exact mul_pos ht (pow_pos (add_pos (hv _) (mul_pos (by norm_num) (hv _))) 2)
    · exact pow_pos (add_pos (hw _) (mul_pos (by norm_num) (hw _))) 2
  refine NativeTransferBudget.unique s a b A B u _ hs hu hc hx hy hd h4 h5 ?_
  have bound := add_le_add (mul_le_mul_of_nonneg_left ((b4 v).trans_eq e4.symm) ht.le)
    ((b5 w).trans_eq e5.symm)
  rw [combine,combine] at bound
  exact le_of_add_le_add_left bound

#print axioms combine
#print axioms unique
end
end NativeTransferRayleigh
