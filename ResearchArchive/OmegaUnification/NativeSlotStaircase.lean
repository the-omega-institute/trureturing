import NativeSlotRetunedLimit
namespace NativeSlotStaircase
open Real Filter NativeSlotIntegerGain NativeSlotRobustHit NativeSlotRetunedLimit
open scoped Topology
noncomputable section

def ratio (B : ℝ) := floorSignal (cut B) / floorSignal B

theorem plateau (rh : RiemannHypothesis) (B r : ℝ) (q : 0 ≤ r)
    (n : ℕ) (p : 0 < n) (l : (n:ℝ) < exp B) (u : exp B ≤ (n:ℝ)+1) :
    Works B r ↔ r < log 2 / (144 * √(n:ℝ)) := by
  have h : 0 < B := one_lt_exp_iff.mp (lt_of_le_of_lt
    (by exact_mod_cast (show 1 ≤ n by omega)) l)
  have e : ⌈exp B⌉₊ = n+1 := by
    apply le_antisymm
    · exact Nat.ceil_le.mpr (by push_cast; exact u)
    have a : n < ⌈exp B⌉₊ := by exact_mod_cast l.trans_le (Nat.le_ceil _)
    omega
  have c : cut B = log n := by simp [cut,e]
  have x : exp (log n/2) = √(n:ℝ) := by
    rw [← Real.sqrt_sq (exp_pos _).le,sq,← exp_add,add_halves,exp_log (by positivity)]
  rw [exactRange rh B r h q,c]
  unfold floorSignal
  rw [neg_div,exp_neg,x]
  ring_nf

theorem error (B : ℝ) (p : 0 < B) :
    1 < ratio B ∧ ratio B - 1 ≤ exp (-B) := by
  let n : ℝ := (⌈exp B⌉₊:ℝ)-1
  have a := Nat.le_ceil (exp B)
  have j : 1 < ⌈exp B⌉₊ := by exact_mod_cast (one_lt_exp_iff.mpr p).trans_le a
  have b : (2:ℝ) ≤ ⌈exp B⌉₊ := by exact_mod_cast (show 2 ≤ ⌈exp B⌉₊ by omega)
  have l : 1 ≤ n := by unfold n; linarith
  have pos : 0 < n := by linarith
  have u : n < exp B := by unfold n; linarith [Nat.ceil_lt_add_one (exp_pos B).le]
  have f : exp B ≤ n+1 := by unfold n; linarith
  have w : ratio B = exp ((B-cut B)/2) := by
    unfold ratio
    rw [div_eq_iff (by unfold floorSignal; positivity : floorSignal B ≠ 0)]
    unfold floorSignal
    rw [← mul_assoc,← exp_add,show (B-cut B)/2 + -B/2 = -cut B/2 by ring]
  have sqr : (ratio B)^2 * n = exp B := by
    rw [w,sq,← exp_add,show (B-cut B)/2+(B-cut B)/2 = B-cut B by ring,
      exp_sub,show exp (cut B) = n from exp_log pos,div_mul_cancel₀ _ pos.ne']
  have large : 1 < ratio B := by
    rw [w,one_lt_exp_iff]
    have h : cut B < B := (log_lt_iff_lt_exp pos).mpr u
    linarith
  refine ⟨large,?_⟩
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos B)]
  have m : exp B ≤ (ratio B + 1)*n := by nlinarith
  have k := mul_le_mul_of_nonneg_left m (sub_nonneg.mpr large.le)
  nlinarith

theorem asymptotic : Tendsto ratio atTop (𝓝 1) := by
  have t : Tendsto (fun B : ℝ => exp (-B)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [eventually_gt_atTop (0:ℝ),t.eventually (gt_mem_nhds he)] with B p u
  obtain ⟨a,b⟩ := error B p
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr a)]
  exact b.trans_lt u

#print axioms plateau
#print axioms asymptotic
end
end NativeSlotStaircase
