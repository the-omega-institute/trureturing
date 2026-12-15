import NativeDyadic

namespace NativeHopfFeedback
open NativeWords
noncomputable section

def state (S : Finset ℕ) := bitState (primeInput S)
def out (S : Finset ℕ) (j : ℕ) := bitSign (drive (primeInput S) (state S) j)

theorem bounds (S : Finset ℕ) (j : ℕ) (hj : 0 < j) :
    |primeInput S j| ≤ 9/128 := by
  obtain ⟨a,b⟩ := node_bound S j hj
  unfold primeInput
  rw [abs_of_nonneg (by positivity)]
  linarith

theorem step (S : Finset ℕ) (j : ℕ) (hj : 0 < j) :
    state S j = primeInput S j +
      (64*state S (j-1)-20*state S (j-4)+state S (j-16))/45 - out S j :=
  bitState_step _ _ hj

theorem paired (S T : Finset ℕ) (j : ℕ) (hj : 0 < j)
    (past : ∀ i, i < j → state S i = state T i)
    (hd : out S j ≠ out T j) :
    out S (j+1) - out T (j+1) = -(out S j - out T j) := by
  have u := step S j hj
  have v := step T j hj
  have w := step S (j+1) (by omega)
  have z := step T (j+1) (by omega)
  rw [past (j-1) (by omega),past (j-4) (by omega),past (j-16) (by omega)] at u
  rw [Nat.add_sub_cancel, past (j+1-4) (by omega),past (j+1-16) (by omega)] at w
  rw [Nat.add_sub_cancel] at z
  have bound (R : Finset ℕ) : |state R (j+1)| ≤ 1 :=
    drive_state_bound _ _ (by rw [bitState,ite_eq_left rfl]) (bounds R)
      (bitState_step _) _
  have estimate :
      |64/45*(out S j-out T j)+(out S (j+1)-out T (j+1))| < 5/2 := by
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp (bound S),abs_le.mp (bound T),
      abs_le.mp (bounds S j hj),abs_le.mp (bounds T j hj),
      abs_le.mp (bounds S (j+1) (by omega)),abs_le.mp (bounds T (j+1) (by omega))]
  have choices (R : Finset ℕ) (i : ℕ) : out R i = 1 ∨ out R i = -1 := by
    unfold out bitSign
    split <;> simp
  rcases choices S j with a|a <;> rcases choices T j with b|b <;>
    rcases choices S (j+1) with c|c <;> rcases choices T (j+1) with d|d <;>
    first | solve | norm_num [a,b] at hd
          | solve | norm_num [a,b,c,d] at estimate
          | norm_num [a,b,c,d]

#print axioms paired
end
end NativeHopfFeedback
