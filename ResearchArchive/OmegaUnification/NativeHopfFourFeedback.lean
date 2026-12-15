import NativeHopfFeedback

namespace NativeHopfFeedback
open NativeWords

theorem options (S T : Finset ℕ) (j : ℕ) (h : out S j ≠ out T j) :
    out S j - out T j = 2 ∨ out S j - out T j = -2 := by
  unfold out bitSign at *
  split_ifs at h ⊢ <;> norm_num at *

theorem four (S T : Finset ℕ) (j : ℕ) (hj : 0 < j)
    (past : ∀ i, i < j → state S i = state T i)
    (h : out S j ≠ out T j)
    (h2 : out S (j+2) ≠ out T (j+2)) (h3 : out S (j+3) ≠ out T (j+3)) :
    out S (j+1) - out T (j+1) = -(out S j - out T j) ∧
    out S (j+2) - out T (j+2) = -(out S j - out T j) ∧
    out S (j+3) - out T (j+3) = out S j - out T j := by
  have first := paired S T j hj past h
  refine ⟨first,?_⟩
  let e := fun i => state S i - state T i
  let b := fun i => out S i - out T i
  have delta (i : ℕ) (lo : j ≤ i) (hi : i ≤ j+3) :
      |e i + b i - 64/45*e (i-1)| ≤ 1/16 := by
    have a := step S i (by omega)
    have c := step T i (by omega)
    rw [past (i-4) (by omega),past (i-16) (by omega)] at a
    have small (R : Finset ℕ) : 0 ≤ primeInput R i ∧ primeInput R i ≤ 1/16 := by
      obtain ⟨p,q⟩ := node_bound R i (by omega)
      unfold primeInput
      constructor <;> linarith
    unfold e b
    rw [abs_le]
    constructor <;> linarith [small S,small T]
  have bound (R : Finset ℕ) : |state R (j+3)| ≤ 1 :=
    drive_state_bound _ _ (by rw [bitState,ite_eq_left rfl]) (bounds R)
      (bitState_step _) _
  have last : -2 ≤ e (j+3) ∧ e (j+3) ≤ 2 := by
    unfold e
    constructor <;> linarith [abs_le.mp (bound S),abs_le.mp (bound T)]
  have z : e (j-1) = 0 := sub_eq_zero.mpr (past _ (by omega))
  have a := abs_le.mp (delta j le_rfl (by omega))
  have c := abs_le.mp (delta (j+1) (by omega) (by omega))
  have d := abs_le.mp (delta (j+2) (by omega) (by omega))
  have f := abs_le.mp (delta (j+3) (by omega) (by omega))
  rw [Nat.add_sub_cancel] at c
  rw [show j+2-1 = j+1 by omega] at d
  rw [show j+3-1 = j+2 by omega] at f
  change b (j+1) = -b j at first
  change b (j+2) = -b j ∧ b (j+3) = b j
  have r : b j = 2 ∨ b j = -2 := options S T _ h
  have s : b (j+2) = 2 ∨ b (j+2) = -2 := options S T _ h2
  have t : b (j+3) = 2 ∨ b (j+3) = -2 := options S T _ h3
  rcases r with r|r <;> rcases s with s|s <;> rcases t with t|t <;>
    constructor <;> linarith only [first,z,a,c,d,f,last,r,s,t]

#print axioms four
end NativeHopfFeedback
