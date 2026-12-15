import NativeDyadic
namespace NativeHopfPeriodThree
open Filter NativeWords
open scoped Topology
noncomputable section

def value (k : ℕ) : ℝ := (if k%3 = 0 then 3 else 2) * (1/2:ℝ)^(k/3)
def f (n : ℕ) := value (Nat.log 2 n)
def side (n : ℕ) : ℕ := if Nat.log 2 n % 3 = 2 then 1 else 2

theorem shift (n j : ℕ) (hn : 0 < n) :
    f (2^j*n) = value (Nat.log 2 n+j) := by
  have h : Nat.log 2 (2^j*n) = Nat.log 2 n+j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,Nat.mul_comm 2,
        Nat.log_mul_base (by decide) (by positivity),ih,Nat.add_assoc]
  exact congrArg value h

theorem half (n : ℕ) (hn : 0 < n) : 2 * f (8*n) = f n := by
  rw [show (8:ℕ) = 2^3 by decide,shift n 3 hn]
  unfold f value
  rw [show (Nat.log 2 n+3)/3 = Nat.log 2 n/3+1 by omega,pow_succ,
    show (Nat.log 2 n+3)%3 = Nat.log 2 n%3 by omega]
  ring

theorem blind (n : ℕ) (hn : 0 < n) :
    f n - 2*f (2^side n*n) + f (2^(side n+side n)*n) = 0 := by
  rw [shift n _ hn,shift n _ hn]
  unfold f side value
  generalize Nat.log 2 n = k
  have h : k%3 = 0 ∨ k%3 = 1 ∨ k%3 = 2 := by omega
  rcases h with h | h | h
  · simp only [h,show (0:ℕ) ≠ 2 by decide,ite_false,ite_true]
    norm_num [show (k+2)%3 = 2 by omega,show (k+4)%3 = 1 by omega,
      show (k+2)/3 = k/3 by omega,show (k+4)/3 = k/3+1 by omega,pow_succ]
    ring
  · norm_num [h,show (k+2)%3 = 0 by omega,show (k+4)%3 = 2 by omega,
      show (k+2)/3 = k/3+1 by omega,show (k+4)/3 = k/3+1 by omega,pow_succ]
    ring
  · norm_num [h,show (k+1)%3 = 0 by omega,show (k+2)%3 = 1 by omega,
      show (k+1)/3 = k/3+1 by omega,show (k+2)/3 = k/3+1 by omega,pow_succ]
    ring

theorem vanishes : Tendsto f atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Nat.log 2 n / 3) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (2^(3*k))] with n hn
    have t := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
    change k ≤ Nat.log 2 n / 3
    omega
  have g := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp h).const_mul 3
  rw [mul_zero] at g
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g ?_ ?_
  · intro n
    unfold f value
    split <;> positivity
  · intro n
    unfold f value
    simp only [Function.comp_apply]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    split <;> norm_num

theorem slow : ¬ controlled f := by
  rintro ⟨C,hC,h⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.and rate_contract)
  have bound (j : ℕ) (n : ℕ) (hn : N ≤ n) (hp : 0 < n) :
      |f n| ≤ (27/32:ℝ)^j * (C*windowRate n) := by
    induction j generalizing n with
    | zero => simpa using (hN n hn).1
    | succ j ih =>
      have r : 64 * windowRate (8*n) ≤ 27 * windowRate n := by
        have a := (hN n hn).2
        have b := (hN (2*n) (by omega)).2
        have c := (hN (2*(2*n)) (by omega)).2
        rw [show 8*n = 2*(2*(2*n)) by ring]
        linarith
      have t := ih (8*n) (by omega) (by omega)
      rw [← half n hp,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),pow_succ]
      linarith only [t,mul_le_mul_of_nonneg_left r
        (show 0 ≤ (27/32:ℝ)^j*C by positivity)]
  have g := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 27/32) (by norm_num)).mul_const (C*windowRate (N+1))
  rw [zero_mul] at g
  have t : |f (N+1)| ≤ 0 :=
    ge_of_tendsto g (Eventually.of_forall fun j => bound j (N+1) (by omega) (by omega))
  have p : 0 < f (N+1) := by unfold f value; split <;> positivity
  exact (not_lt_of_ge t) (abs_pos.mpr p.ne')

#print axioms slow
#print axioms vanishes
#print axioms blind
end
end NativeHopfPeriodThree
