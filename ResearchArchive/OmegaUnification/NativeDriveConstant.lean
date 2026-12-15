import Mathlib.Tactic.Ring

namespace NativeDrive

-- State integer at index j is scaled by 45^(j-1), with state zero at j=0.
def feedback (z : ℕ → ℤ) (j : ℕ) :=
  64*z (j-1) - 20*45^3*z (j-4) + 45^15*z (j-16)

theorem feedback_mod (z : ℕ → ℤ) (j : ℕ) :
    feedback z j % 3 = z (j-1) % 3 := by
  have h : feedback z j = z (j-1) +
      3*(21*z (j-1)-20*15*45^2*z (j-4)+15*45^14*z (j-16)) := by
    unfold feedback
    ring
  rw [h,Int.add_mul_emod_self_left]

theorem constant_mod (z b : ℕ → ℤ) (h : z 1 = -1)
    (hs : ∀ j, 2 ≤ j → z j = feedback z j - 45^(j-1)*b j) :
    ∀ j, 1 ≤ j → z j % 3 = 2 := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => rw [h]; decide
  | succ n hn ih =>
    rw [hs (n+1) (by omega)]
    have hd : 3 ∣ (45:ℤ)^n * b (n+1) :=
      dvd_mul_of_dvd_left (dvd_pow (by decide : (3:ℤ) ∣ 45) (by omega)) _
    rw [Nat.add_sub_cancel,Int.sub_emod,Int.emod_eq_zero_of_dvd hd,sub_zero,
      Int.emod_emod,feedback_mod,Nat.add_sub_cancel,ih]

theorem feedback_ne (z b : ℕ → ℤ) (h : z 1 = -1)
    (hs : ∀ j, 2 ≤ j → z j = feedback z j - 45^(j-1)*b j)
    (j : ℕ) (hj : 2 ≤ j) : feedback z j ≠ 0 := by
  have hm := (feedback_mod z j).trans (constant_mod z b h hs (j-1) (by omega))
  intro he
  rw [he] at hm
  contradiction

#print axioms feedback_ne
end NativeDrive
