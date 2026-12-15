import NativeHopfNoiseGain
namespace NativeHopfSharedNoise
open NativeHopfNoiseGain NativeHopfTruncate Finset
noncomputable section

def diff (e : ℕ → ℝ) (j : ℕ) := e j - 2*e (j+1) + e (j+2)

theorem endpoint (S : Finset ℕ) (n J : ℕ) (e : ℕ → ℝ) :
    measured S n J (diff e) - approx S n J =
      e 0 - ((J:ℝ)+1)*e J + J*e (J+1) := by
  induction J with
  | zero => simp [measured,approx]
  | succ J ih =>
    unfold measured approx at *
    rw [sum_range_succ,sum_range_succ,diff]
    push_cast
    linarith

theorem sharp (S : Finset ℕ) (n J : ℕ) (hj : 0 < J) (ε B : ℝ) (hε : 0 ≤ ε) :
    (∀ e : ℕ → ℝ, (∀ j ≤ J+1, |e j| ≤ ε) →
      |measured S n J (diff e) - approx S n J| ≤ B) ↔ 2*((J:ℝ)+1)*ε ≤ B := by
  constructor
  · intro h
    let e := fun j : ℕ => if j = J then -ε else ε
    have he (j : ℕ) (_ : j ≤ J+1) : |e j| ≤ ε := by
      unfold e
      split <;> simp [abs_of_nonneg hε]
    have a := h e he
    rw [endpoint] at a
    simp only [e,ite_eq_right (Ne.symm hj.ne'),ite_true,
      ite_eq_right (Nat.succ_ne_self J)] at a
    linarith [(abs_le.mp a).2]
  · intro h e he
    rw [endpoint,abs_le]
    have a := abs_le.mp (he 0 (by omega))
    have b := abs_le.mp (he J (by omega))
    have c := abs_le.mp (he (J+1) le_rfl)
    have p : 0 ≤ (J:ℝ) := by positivity
    constructor <;> linarith [mul_le_mul_of_nonneg_left b.1 p,
      mul_le_mul_of_nonneg_left b.2 p,mul_le_mul_of_nonneg_left c.1 p,
      mul_le_mul_of_nonneg_left c.2 p]

open NativeHopfNormal

theorem safe_arc (x ε : ℝ) (e : ℕ → ℝ) (j : ℕ)
    (h : |reduceArc x| + 4*ε < 128)
    (a : |e j| ≤ ε) (b : |e (j+1)| ≤ ε) (c : |e (j+2)| ≤ ε) :
    reduceArc (x + diff e j) = reduceArc x + diff e j := by
  have small : |reduceArc x + diff e j| < 128 := by
    rw [abs_lt]
    unfold diff
    constructor <;> linarith [abs_le.mp a,abs_le.mp b,abs_le.mp c,
      le_abs_self (reduceArc x), neg_le_abs (reduceArc x)]
  have eq : branch (x + diff e j) = branch x := by
    unfold branch
    rw [Int.floor_eq_iff]
    unfold reduceArc branch at small
    constructor <;> linarith [abs_lt.mp small]
  unfold reduceArc
  rw [eq]
  ring

#print axioms safe_arc
#print axioms endpoint
#print axioms sharp
end
end NativeHopfSharedNoise
