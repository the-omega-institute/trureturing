import NativeTransferUnique
namespace NativeTransferBudget
open Finset
noncomputable section

def triple (i : Fin 16) : ℕ × ℕ × ℕ :=
  ([(0,1,4),(0,2,4),(0,3,4),(1,2,4),(1,3,4),(2,3,4),
    (0,1,5),(0,2,5),(0,3,5),(0,4,5),(1,2,5),(1,3,5),(1,4,5),
    (2,3,5),(2,4,5),(3,4,5)] : List (ℕ × ℕ × ℕ))[i.val]'(by exact i.isLt)

def slope (s : ℝ) (i : Fin 16) (j : ℕ) :=
  if j = (triple i).1 ∨ j = (triple i).2.1 ∨ j = (triple i).2.2 then (1:ℝ) else -s

def budget (s : ℝ) (u : Fin 4 → ℝ) (a b : ℝ) (i : Fin 16) :=
  1 + (∑ j, slope s i j.val * u j) + slope s i 4*a + slope s i 5*b

def grad (s : ℝ) (c x : Fin 16 → ℝ) (j : ℕ) :=
  ∑ i, (-c i / x i^2) * slope s i j

theorem tangent (s a b A B : ℝ) (u : Fin 4 → ℝ) (c : Fin 16 → ℝ)
    (h4 : grad s c (budget s 0 a b) 4 = 0)
    (h5 : grad s c (budget s 0 a b) 5 = 0) :
    (∑ i, -(c i*(budget s u A B i-budget s 0 a b i)/(budget s 0 a b i)^2)) =
    ∑ j, grad s c (budget s 0 a b) j.val * u j := by
  let x := budget s 0 a b
  have step (i : Fin 16) : -(c i*(budget s u A B i-x i)/x i^2) =
      (∑ j, (-c i/x i^2)*slope s i j.val*u j) +
        (-c i/x i^2)*slope s i 4*(A-a) + (-c i/x i^2)*slope s i 5*(B-b) := by
    have d : budget s u A B i-x i = (∑ j, slope s i j.val*u j) +
        slope s i 4*(A-a) + slope s i 5*(B-b) := by
      simp [x,budget]
      ring
    rw [d]
    simp only [mul_assoc,← mul_sum]
    ring
  change (∑ i, -(c i*(budget s u A B i-x i)/x i^2)) = _
  simp only [step,sum_add_distrib,← sum_mul]
  rw [sum_comm]
  unfold grad at h4 h5 ⊢
  unfold x
  rw [h4,h5]
  simp [sum_mul]

theorem unique (s a b A B : ℝ) (u : Fin 4 → ℝ) (c : Fin 16 → ℝ)
    (hs : 0 < s) (hu : ∀ j, 0 ≤ u j) (hc : ∀ i, 0 < c i)
    (hx : ∀ i, 0 < budget s 0 a b i) (hy : ∀ i, 0 < budget s u A B i)
    (hd : ∀ j : Fin 4, 0 < grad s c (budget s 0 a b) j.val)
    (h4 : grad s c (budget s 0 a b) 4 = 0)
    (h5 : grad s c (budget s 0 a b) 5 = 0)
    (bound : (∑ i, c i / budget s u A B i) ≤ ∑ i, c i / budget s 0 a b i) :
    (∀ j, u j = 0) ∧ A = a ∧ B = b := by
  refine NativeTransferUnique.unique c _ _ _ u s a b A B hc hx hy hd hu hs
    (tangent s a b A B u c h4 h5) ?_ bound
  intro h
  have u0 : u = 0 := funext h
  rw [u0]
  have t6 : triple 6 = (0,1,5) := by decide
  have t9 : triple 9 = (0,4,5) := by decide
  simp [budget,slope,t6,t9]
  constructor <;> ring

#print axioms unique
#print axioms tangent
end
end NativeTransferBudget
