import NativeSlotScalarCode
namespace NativeSlotDyadicMinimum
open Real NativeSlotProjectedCorner NativeSlotScalarCode
noncomputable section

theorem oddBound (x a : ℝ) (h : x < a + log 2) :
    exp (-a/2)*log 2 < exp (-x/2)*log 3 := by
  have r : exp ((x-a)/2)^2 < 2 := by
    rw [sq,← exp_add,add_halves]
    exact (lt_log_iff_exp_lt (by norm_num : (0:ℝ)<2)).mp (by linarith)
  have l : exp ((x-a)/2) < 3/2 := by nlinarith
  have j := log_lt_log (by norm_num : (0:ℝ)<2^3) (by norm_num : (2:ℝ)^3 < 3^2)
  rw [log_pow,log_pow] at j
  norm_num at j
  rw [show exp (-a/2) = exp (-x/2)*exp ((x-a)/2) by rw [← exp_add]; congr 1; ring,
    mul_assoc]
  apply mul_lt_mul_of_pos_left _ (exp_pos _)
  linarith [mul_lt_mul_of_pos_right l (log_pos (by norm_num : (1:ℝ)<2))]

theorem strict (x : ℝ) (n : ℕ) (m : ℕ) (e : exp x = m) (p : IsPrimePow m)
    (cap : x < ((n:ℝ)+1)*log 2) (ne : x ≠ (n:ℝ)*log 2) :
    exp (-((n:ℝ)*log 2)/2)*log 2 < atom x := by
  unfold atom mass
  rw [e,Nat.floor_natCast,ite_eq_left rfl,ArithmeticFunction.vonMangoldt_apply,ite_eq_left p]
  have a := log_pos (by norm_num : (1:ℝ)<2)
  by_cases b : m.minFac = 2
  · obtain ⟨k,_,_,f⟩ := (isPrimePow_nat_iff_bounded_log_minFac m).mp p
    rw [b] at f
    have z : x = (k:ℝ)*log 2 := by
      apply exp_injective
      rw [e,f,exp_nat_mul,exp_log (by norm_num)]
      push_cast
      rfl
    have i : k < n+1 := by
      have l : (k:ℝ) < n+1 := by
        apply lt_of_mul_lt_mul_right _ a.le
        rwa [← z]
      exact_mod_cast l
    have lt : x < (n:ℝ)*log 2 := by
      apply lt_of_le_of_ne _ ne
      rw [z]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k ≤ n by omega)) a.le
    rw [b,Nat.cast_ofNat]
    exact mul_lt_mul_of_pos_right (exp_lt_exp.mpr (by linarith)) a
  have l := (Nat.minFac_prime p.ne_one).two_le
  have c : (3:ℝ) ≤ m.minFac := by exact_mod_cast (show 3 ≤ m.minFac by omega)
  exact (oddBound x _ (by linarith : x < (n:ℝ)*log 2+log 2)).trans_le
    (mul_le_mul_of_nonneg_left (log_le_log (by norm_num) c) (exp_pos _).le)

theorem minimum (n : ℕ) :
    let a := ((n:ℝ)+1)*log 2
    atom a = exp (-a/2)*log 2 ∧
    ∀ x : ℝ, x < a+log 2 → (∃ m : ℕ, exp x = m ∧ IsPrimePow m) →
      x ≠ a → atom a < atom x := by
  refine ⟨dyadic n,?_⟩
  rintro x h ⟨m,e,p⟩ ne
  rw [dyadic]
  simpa only [Nat.cast_add,Nat.cast_one] using strict x (n+1) m e p
    (by push_cast; linarith) (by push_cast; exact ne)

#print axioms minimum
end
end NativeSlotDyadicMinimum
