import NativeSlotTailRefined
namespace NativeSlotTailSecond
open Real Filter Set NativeSlotTail NativeSlotShell NativeSlotTailRefined
open scoped Topology
noncomputable section

def raw (T : ℝ) :=
  ∑ ρ ∈ (Zeta23.zerosIn_finite T (2*T)).toFinset,
    (Zeta23.zeroMult ρ : ℝ)*(1/ρ.im^2)

theorem correction (T : ℝ) (p : 0 < T) :
    |raw T - mass T (2*T)| ≤ Z/(4*T^2) := by
  have q : T ≤ 2*T := by linarith
  have m : mass T (2*T) ≤ Z := by
    have u : M (2*T) ≤ Z := ge_of_tendsto converges
      ((eventually_ge_atTop (2*T)).mono fun _ h => NativeSlotTail.mono h)
    rw [NativeSlotTail.add T _ p.le q] at u
    have v : 0 ≤ M T := by unfold M mass; positivity
    linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right m (by positivity : 0 ≤ 4*T^2))
  unfold raw mass
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro ρ hr
  simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at hr
  have r := hr.2.1
  have s := p.trans r
  generalize (Zeta23.zeroMult ρ : ℕ) = n
  rw [show (n : ℝ)*(1/ρ.im^2) - n/(ρ.im^2+1/4) =
    n/(ρ.im^2+1/4)/(4*ρ.im^2) by field_simp; ring, abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by gcongr)

def E (T : ℝ) := Z - M T - model T

theorem step : Tendsto (fun T => |E T - E (2*T)| * T) atTop (𝓝 0) := by
  obtain ⟨B,K,U,_,_,_,h⟩ := dyadic
  have q : Tendsto (fun t : ℝ => (log t)^2/t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have l := q.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have r := (tendsto_const_nhds (x := (Z+9*B)/4)).div_atTop
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have a := r.add (l.const_mul (9*K/2))
  rw [mul_zero,add_zero] at a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a
  · filter_upwards [eventually_gt_atTop 0] with T p
    exact mul_nonneg (abs_nonneg _) p.le
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop U] with T p u
  have d := add_le_add (correction T p) (h T u)
  rw [abs_sub_comm (raw T)] at d
  unfold E
  rw [NativeSlotTail.add T (2*T) p.le (by linarith),
    show Z-M T-model T-(Z-(M T+mass T (2*T))-model (2*T)) =
      mass T (2*T)-(model T-model (2*T)) by ring]
  refine (mul_le_mul_of_nonneg_right ((abs_sub_le _ (raw T) _).trans d) p.le).trans ?_
  simp only [Function.comp_apply,id_eq]
  exact le_of_eq (by field_simp; ring)

theorem vanishes : Tendsto E atTop (𝓝 0) := by
  have r := (tendsto_const_nhds (x := 1-log (2*π))).div_atTop
    (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.add r).div_const (2*π)
  have a := (converges.const_sub Z).sub h
  simp only [sub_self,add_zero,zero_div] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0] with T p
  unfold E model
  dsimp
  field_simp
  ring

theorem second : Tendsto (fun T => E T * T) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨U,u⟩ := eventually_atTop.1 (step.eventually
    (gt_mem_nhds (by positivity : (0:ℝ) < ε/4)))
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop U] with T p t
  have b (n : ℕ) : |E T| ≤ |E (2^n*T)| + ε/(2*T) - ε/(2*(2^n*T)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',mul_assoc]
      let x := (2:ℝ)^n*T
      have px : 0 < x := by unfold x; positivity
      have s : |E x - E (2*x)| * x < ε/4 :=
        u x (t.trans (le_mul_of_one_le_left p.le (one_le_pow₀ (by norm_num))))
      have j := (lt_div_iff₀ px).mpr s
      have k : ε/4/x = ε/(2*x) - ε/(2*(2*x)) := by field_simp; ring
      rw [k] at j
      have a := abs_sub_abs_le_abs_sub (E x) (E (2*x))
      change |E T| ≤ |E x| + ε/(2*T) - ε/(2*x) at ih
      change |E T| ≤ |E (2*x)| + ε/(2*T) - ε/(2*(2*x))
      linarith [le_abs_self (|E x| - |E (2*x)|)]
  have l := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const p
  have v := (((vanishes.comp l).abs.add_const (ε/(2*T))).sub
    ((tendsto_const_nhds (x := ε)).div_atTop (l.const_mul_atTop (by norm_num : (0:ℝ)<2))))
  have a := ge_of_tendsto v (Eventually.of_forall b)
  rw [abs_zero,zero_add,sub_zero] at a
  rw [Real.dist_eq,sub_zero,abs_mul,abs_of_pos p]
  apply (mul_le_mul_of_nonneg_right a p.le).trans_lt
  rw [show ε/(2*T)*T = ε/2 by field_simp]
  linarith

theorem exactPath (a : ℝ) (ha : 0 < a) (D T : ℕ → ℝ)
    (ht : Tendsto T atTop atTop) (hd : ∀ᶠ n in atTop, 0 < D n ∧ D n < 1)
    (eq : ∀ᶠ n in atTop, T n * D n = a * log (1/D n)) :
    Tendsto (fun n => (Z-M (T n))*T n -
      (log (1/D n) + log (log (1/D n)))/(2*π)) atTop
        (𝓝 ((log a+1-log (2*π))/(2*π))) := by
  have l := (second.comp ht).add_const ((log a+1-log (2*π))/(2*π))
  rw [zero_add] at l
  apply l.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hd,eq] with n p d e
  have q := d.1
  have r : 0 < log (1/D n) := log_pos ((lt_div_iff₀ q).mpr (by simpa using d.2))
  have w : log (T n) = log a + log (log (1/D n)) + log (1/D n) := by
    rw [show T n = a * log (1/D n) * (1/D n) by rw [← e]; field_simp,
      log_mul (by positivity) (by positivity),log_mul ha.ne' r.ne']
  simp only [Function.comp_apply,E,model,w]
  field_simp
  ring

#print axioms exactPath
#print axioms second
#print axioms vanishes
#print axioms step
#print axioms correction
end
end NativeSlotTailSecond
