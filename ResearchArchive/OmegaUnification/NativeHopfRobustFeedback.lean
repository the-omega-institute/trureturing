import NativeHopfFeedback
namespace NativeHopfFeedback
open NativeWords

theorem robust (S T : Finset ℕ) (j : ℕ) (hj : 0 < j)
    (past : ∀ d ∈ ({1,3,4,15,16} : Finset ℕ),
      |state S (j-d) - state T (j-d)| ≤ 1/5)
    (hd : out S j ≠ out T j) :
    out S (j+1) - out T (j+1) = -(out S j - out T j) := by
  have u := step S j hj
  have v := step T j hj
  have w := step S (j+1) (by omega)
  have z := step T (j+1) (by omega)
  rw [Nat.add_sub_cancel,show j+1-4 = j-3 by omega,show j+1-16 = j-15 by omega] at w z
  have bound (R : Finset ℕ) : |state R (j+1)| ≤ 1 :=
    drive_state_bound _ _ (by rw [bitState,ite_eq_left rfl]) (bounds R)
      (bitState_step _) _
  have small (R : Finset ℕ) (i : ℕ) (hi : 0 < i) :
      0 ≤ primeInput R i ∧ primeInput R i ≤ 1/16 := by
    obtain ⟨a,b⟩ := node_bound R i hi
    unfold primeInput
    constructor <;> linarith
  have estimate :
      |64/45*(out S j-out T j)+(out S (j+1)-out T (j+1))| < 128/45 := by
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp (bound S),abs_le.mp (bound T),
      small S j hj,small T j hj,small S (j+1) (by omega),small T (j+1) (by omega),
      abs_le.mp (past 1 (by simp)),
      abs_le.mp (past 3 (by simp)),
      abs_le.mp (past 4 (by simp)),
      abs_le.mp (past 15 (by simp)),
      abs_le.mp (past 16 (by simp))]
  have choices (R : Finset ℕ) (i : ℕ) : out R i = 1 ∨ out R i = -1 := by
    unfold out bitSign
    split <;> simp
  rcases choices S j with a|a <;> rcases choices T j with b|b <;>
    rcases choices S (j+1) with c|c <;> rcases choices T (j+1) with d|d <;>
    first | solve | norm_num [a,b] at hd
          | solve | norm_num [a,b,c,d] at estimate
          | norm_num [a,b,c,d]

#print axioms robust
end NativeHopfFeedback
