import NativeSlotCancel
namespace NativeSlotWaveBound
open Real Filter NativeSlotWave NativeSlotKernel NativeSlotCancel
open scoped Topology
noncomputable section

def H (B K x t : ℝ) :=
  (B+K*(log (2*t))^2)*((3+x*t)/t^2) + (4*log (2*t)+1)/(t^2*x)

theorem contract (B K x t : ℝ) (b : 0 ≤ B) (k : 0 ≤ K) (p : 0 < x)
    (q : 0 < t) (l : 5*log 2 ≤ log (2*t)) :
    H B K x (2*t) ≤ 3/4*H B K x t := by
  have r : 0 < log 2 := log_pos (by norm_num)
  have s : 0 < log (2*t) := by linarith
  unfold H
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : 2*t ≠ 0), mul_add (3/4 : ℝ)]
  apply add_le_add
  · have a : B+K*(log 2+log (2*t))^2 ≤ 3/2*(B+K*log (2*t)^2) := by
      have u : (log 2+log (2*t))^2 ≤ 3/2*log (2*t)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ log (2*t)+5*log 2 by positivity),
          mul_nonneg (sub_nonneg.mpr l) r.le]
      linarith [mul_le_mul_of_nonneg_left u k]
    refine (mul_le_mul_of_nonneg_right a (by positivity : 0 ≤ (3+x*(2*t))/(2*t)^2)).trans ?_
    field_simp
    nlinarith [mul_nonneg k (sq_nonneg (log (2*t)))]
  · field_simp
    linarith

theorem uniform : ∃ B K : ℝ, 0 ≤ B ∧ 0 ≤ K ∧
    ∀ᶠ T : ℝ in atTop, ∀ x : ℝ, 0 < x → |G x - F x T| ≤ 4*H B K x T := by
  obtain ⟨B,K,U,b,k,u,h⟩ := finiteBound
  refine ⟨B,K,b,k,?_⟩
  filter_upwards [eventually_ge_atTop U, tendsto_log_atTop.eventually
    (eventually_ge_atTop (5*log 2))] with T t l
  intro x p
  have q := zero_lt_one.trans (u.trans_le t)
  have g (y : ℝ) (v : T ≤ y) : 5*log 2 ≤ log (2*y) :=
    l.trans (log_le_log q (by linarith))
  have a (n : ℕ) : |G x - F x T| ≤ |G x - F x (2^n*T)| + 4*H B K x T -
      4*H B K x (2^n*T) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      let y := (2:ℝ)^n*T
      have v : T ≤ y := le_mul_of_one_le_left q.le (one_le_pow₀ (by norm_num))
      have r := q.trans_le v
      have w : y ≤ 2*y := by linarith
      have d : |F x (2*y)-F x y| ≤ H B K x y := by
        rw [block _ _ _ r.le w]
        refine (h y (2*y) x (t.trans v) w p).trans (le_of_eq ?_)
        rw [abs_of_pos p]
        unfold H
        field_simp
        ring
      have m := (abs_sub_le (G x) (F x (2*y)) (F x y))
      have c := contract B K x y b k p r (g y v)
      change |G x - F x T| ≤ |G x - F x y| + 4*H B K x T - 4*H B K x y at ih
      change |G x - F x T| ≤ |G x - F x (2*y)| + 4*H B K x T - 4*H B K x (2*y)
      linarith
  have s := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const q
  have z := (((limit x).comp s).const_sub (G x)).abs.add_const (4*H B K x T)
  rw [sub_self,abs_zero,zero_add] at z
  apply ge_of_tendsto z
  apply Eventually.of_forall
  intro n
  refine (a n).trans (sub_le_self _ ?_)
  have j := g (2^n*T) (le_mul_of_one_le_left q.le (one_le_pow₀ (by norm_num)))
  have e : 0 < log (2*(2^n*T)) := lt_of_lt_of_le (by have : 0 < log 2 := log_pos (by norm_num); positivity) j
  unfold H
  positivity

theorem scaled (T x : ℕ → ℝ) (c : ℝ) (p : 0 < c)
    (ht : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => x n*T n/log (T n)) atTop (𝓝 c)) :
    ∀ᶠ n in atTop, |G (x n)-F (x n) (T n)| * T n < 16/c+1 := by
  obtain ⟨B,K,_,_,h⟩ := uniform
  have q : Tendsto (fun t : ℝ => (log t)^3/t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have l := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_log_atTop.comp ht)
  have r := (l.const_mul (log 2)).add_const 1
  have a := ((((l.pow 2).const_mul B).add ((r.pow 2).const_mul K)).mul
    ((l.const_mul 3).add hx)).mul (q.comp ht)
  have v := (a.add (((r.const_mul 4).add l).div hx p.ne')).const_mul 4
  simp only [mul_zero,zero_add,one_pow,mul_one,add_zero] at v
  filter_upwards [ht.eventually h,ht.eventually (eventually_gt_atTop 1),
    hx.eventually (lt_mem_nhds p),v.eventually (gt_mem_nhds
      (show 4*(4/c) < 16/c+1 by field_simp; linarith))] with n u t d e
  have j := zero_lt_one.trans t
  have k := log_pos t
  have y : 0 < x n := by
    by_contra! z
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg z j.le) k.le)) d
  refine (mul_le_mul_of_nonneg_right (u _ y) j.le).trans_lt ?_
  simp only [Function.comp_apply,Pi.div_apply] at e
  unfold H
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) j.ne']
  convert e using 1
  field_simp

#print axioms scaled
#print axioms uniform
#print axioms contract
end
end NativeSlotWaveBound
