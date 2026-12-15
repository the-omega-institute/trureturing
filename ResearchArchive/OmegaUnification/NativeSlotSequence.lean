import NativeSlotCancel
import NativeSlotScale
namespace NativeSlotSequence
open Real Filter NativeSlotCancel NativeSlotWave NativeSlotKernel NativeSlotTail
open NativeSlotScale NativeSlotLag NativeSlotWeights NativeSlotCutoff
open scoped Topology
noncomputable section

theorem finite (T x : ℕ → ℝ) (c b : ℝ) (p : 1 < b) (hc : 0 < c)
    (ht : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => x n*T n/log (T n)) atTop (𝓝 c)) :
    Tendsto (fun n => (F (x n) (b*T n)-F (x n) (T n))*T n/log (T n)) atTop (𝓝 0) := by
  obtain ⟨B,K,U,_,_,_,h⟩ := finiteBound
  have l := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_log_atTop
  have r : Tendsto (fun t => log (b*t)/log t) atTop (𝓝 1) := by
    have h := ((tendsto_const_nhds (x := log b)).div_atTop tendsto_log_atTop).add_const 1
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1] with t ht
    rw [log_mul (zero_lt_one.trans p).ne' (zero_lt_one.trans ht).ne',add_div,div_self (log_pos ht).ne']
  have q : Tendsto (fun t : ℝ => (log t)^2/t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have L := l.comp ht
  have R := r.comp ht
  have Q := q.comp ht
  have A := ((((L.pow 2).const_mul B).add ((R.pow 2).const_mul K)).mul Q).mul
    (L.add ((hx.add (L.const_mul 2)).mul_const (b-1)))
  have D := (((R.const_mul 2).add ((L.add (R.const_mul 2)).mul_const (b-1))).mul L).div hx hc.ne'
  have m : Tendsto (fun n => major B K b (1/log (T n)) (log (b*T n)/log (T n))
      ((log (T n))^2/T n) (x n*T n/log (T n))) atTop (𝓝 0) := by
    simpa [major,Pi.div_def,Function.comp_def] using A.add D
  apply squeeze_zero_norm' _ m
  filter_upwards [ht.eventually (eventually_ge_atTop U),ht.eventually (eventually_gt_atTop 1),
    hx.eventually (lt_mem_nhds hc)] with n u ht v
  have a := zero_lt_one.trans ht
  have l := log_pos ht
  have y : 0 < x n := by
    have e := (lt_div_iff₀ l).mp v
    rw [zero_mul] at e
    exact pos_of_mul_pos_left e a.le
  have z := le_mul_of_one_le_left a.le p.le
  rw [Real.norm_eq_abs,block _ _ _ a.le z,abs_div,abs_mul,abs_of_pos a,abs_of_pos l]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h (T n) (b*(T n)) (x n) u z y) a.le) l.le) ?_
  apply le_of_eq
  rw [abs_of_pos y]
  unfold major
  field_simp
  ring


theorem cancelSeq (T x : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (ht : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => x n*T n/log (T n)) atTop (𝓝 c)) :
    Tendsto (fun n => (G (x n)-F (x n) (T n))*T n/log (T n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  obtain ⟨b,t,v⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (((tendsto_const_nhds (x := C)).div_atTop tendsto_id).eventually (gt_mem_nhds e))).exists
  have p := zero_lt_one.trans t
  have u := ((far b p).comp ht).add (finite T x c b t hc ht hx).abs
  rw [abs_zero,add_zero] at u
  filter_upwards [u.eventually (gt_mem_nhds v),ht.eventually (eventually_gt_atTop 1)] with n a r
  rw [Real.dist_eq,sub_zero]
  have l := log_pos r
  have q := zero_lt_one.trans r
  refine lt_of_le_of_lt ?_ a
  simp only [Function.comp_apply]
  rw [abs_div,abs_mul,abs_of_pos l,abs_of_pos q,abs_div,abs_mul,abs_of_pos l,abs_of_pos q,
    ← add_div,← add_mul]
  apply div_le_div_of_nonneg_right _ l.le
  apply mul_le_mul_of_nonneg_right _ q.le
  exact (abs_sub_le _ (F (x n) (b*T n)) _).trans (add_le_add_left (bound _ _) _)


theorem lagTail (T D : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (ht : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => T n*D n/log (T n)) atTop (𝓝 c))
    (j : ℕ) (hj : 1 ≤ j) :
    Tendsto (fun n => (G (j*D n)-F (j*D n) (T n))/D n) atTop (𝓝 0) := by
  have p : 0 < (j:ℝ) := by exact_mod_cast hj
  have t := cancelSeq T (fun n => j*D n) (j*c) (mul_pos p hc) ht
    (by simpa only [← mul_div_assoc,← mul_assoc,mul_comm (T _) (D _)] using hx.const_mul (j:ℝ))
  have h := t.div hx hc.ne'
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n a
  have l := log_pos a
  have r := zero_lt_one.trans a
  simp only [Pi.div_apply]
  field_simp

theorem positive : 0 < Z := by
  obtain ⟨t,h,v⟩ := ((eventually_gt_atTop (1:ℝ)).and
    (NativeSlotTail.tail.eventually (lt_mem_nhds (by positivity : (0:ℝ) < 1/(2*π))))).exists
  have p := zero_lt_one.trans h
  have r := (lt_div_iff₀ (log_pos h)).mp v
  rw [zero_mul] at r
  have m : 0 ≤ M t := Finset.sum_nonneg fun _ _ => by positivity
  exact m.trans_lt (sub_pos.mp (pos_of_mul_pos_left r p.le))

def lags (D T : ℕ → ℝ) (n j : ℕ) := F (j*D n) (T n)

theorem actual (T D : ℕ → ℝ) (c : ℝ)
    (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => T n*D n / log (1/D n)) atTop (𝓝 (2/(π*coeff 6))))
    (hg : Tendsto (fun x => (G x-Z)/x + log (1/x)/4) (𝓝[>] 0) (𝓝 c)) :
    ∀ᶠ n in atTop,
      (∀ k ∈ ([2,4,8,10] : List ℤ), log (3/2)/(96*Z)*D n ≤ weight (M (T n)) (lags D T n) k) ∧
      (∀ k ∈ ([1,3,5,7,9,11] : List ℤ), 1/(96*Z)*(D n*log (1/D n)) ≤
        weight (M (T n)) (lags D T n) k) := by
  have u := positiveSix
  have p : 0 < 2/(π*coeff 6) := by positivity
  have r := (scale D T _ p hd hD hT hx).2
  exact book G (lags D T) D (fun n => M (T n)) T Z c positive hd hD hT
    (NativeSlotTail.tail.comp hT) hx hg (fun j a _ => lagTail T D _ p hT r j a)

#print axioms positive
#print axioms actual
#print axioms lagTail
#print axioms finite
#print axioms cancelSeq
end
end NativeSlotSequence
