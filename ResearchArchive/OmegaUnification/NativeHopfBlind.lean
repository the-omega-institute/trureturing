import NativeDyadic
import Mathlib.Analysis.SpecificLimits.Normed
namespace NativeHopfBlind
open NativeWords Filter
open scoped Topology
noncomputable section

def wave (j : ℕ) : ℝ := if j%3 = 2 then 0 else (1/2:ℝ)^(j/3)
def signal (n : ℕ) := wave (Nat.log 2 n)

theorem vanish : Tendsto signal atTop (𝓝 0) := by
  have h : Tendsto (fun n => Nat.log 2 n / 3) atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (2^(3*k))] with n hn
    have t := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) hn
    omega
  have p := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).comp h
  refine squeeze_zero (fun n => ?_) (fun n => ?_) p
  · unfold signal wave
    split <;> positivity
  · simp only [Function.comp_apply,signal,wave]
    split <;> first | exact le_rfl | positivity

theorem blind (n : ℕ) (hn : 0 < n) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ b ∧ b ≤ 3 ∧
      signal n - signal (2^a*n) - signal (2^b*n) + signal (2^(a+b)*n) = 0 := by
  let j := Nat.log 2 n
  have u (i : ℕ) : signal (2^i*n) = wave (j+i) := by
    unfold signal
    congr 1
    induction i with
    | zero => simp [j]
    | succ i ih =>
      rw [pow_succ',mul_assoc,mul_comm 2,Nat.log_mul_base (by decide) (by positivity),ih,
        Nat.add_assoc]
  have w : signal n = wave j := rfl
  rcases show j%3 = 0 ∨ j%3 = 1 ∨ j%3 = 2 by omega with h|h|h
  · refine ⟨1,3,by decide,by decide,by decide,by decide,?_⟩
    rw [u,u,u,w]
    simp [wave,h,show (j+1)/3 = j/3 by omega,show (j+(1+3))/3 = (j+3)/3 by omega,
      show (j+1)%3 = 1 by omega,show (j+3)%3 = 0 by omega,show (j+(1+3))%3 = 1 by omega]
  · refine ⟨2,2,by decide,by decide,by decide,by decide,?_⟩
    rw [u,u,w]
    simp [wave,h,show (j+2)%3 = 0 by omega,show (j+(2+2))%3 = 2 by omega,
      show (j+2)/3 = j/3+1 by omega,pow_succ]
    ring
  · refine ⟨3,3,by decide,by decide,by decide,by decide,?_⟩
    rw [u,u,w]
    simp [wave,h,show (j+3)%3 = 2 by omega,show (j+(3+3))%3 = 2 by omega]

theorem slow : ¬ controlled signal := by
  rintro ⟨C,_,h⟩
  have ht := (summable_pow_mul_geometric_of_norm_lt_one 2
    (by norm_num : ‖(1/4:ℝ)‖ < 1)).tendsto_atTop_zero
  have s := ht.const_mul (C*(Real.log 8)^2)
  rw [mul_zero] at s
  have t := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 8)
  obtain ⟨k,hk,u⟩ := ((t.eventually h).and
    (s.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))).exists
  have eq : signal (8^k) = (1/2:ℝ)^k := by
    unfold signal wave
    rw [show (8:ℕ)^k = 2^(3*k) by rw [pow_mul]; norm_num,
      Nat.log_pow (by decide : 1 < (2:ℕ))]
    simp
  change |signal (8^k)| ≤ _ at hk
  rw [eq,abs_of_pos (by positivity : (0:ℝ) < (1/2:ℝ)^k),windowRate] at hk
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hk
  have b := mul_le_mul_of_nonneg_right hk (show 0 ≤ (2:ℝ)^k by positivity)
  rw [← mul_pow,show (1/2:ℝ)*2 = 1 by norm_num,one_pow] at b
  change C*(Real.log 8)^2*((k:ℝ)^2*(1/4:ℝ)^k) < 1 at u
  apply u.not_ge
  apply b.trans
  apply le_of_eq
  rw [show (1/4:ℝ)^k = 2^k/8^k by rw [← div_pow]; norm_num]
  ring

#print axioms slow
#print axioms blind
#print axioms vanish
end
end NativeHopfBlind
