import NativeSlotSharpEndpoint
namespace NativeSlotNegative
open Real Filter NativeSlotWave NativeSlotTail NativeSlotShell NativeSlotKernel
open scoped Topology
noncomputable section

def phase (T : ℝ) := 2*π/3/T

theorem segment (T a b c : ℝ) (t : 1 < T) (p : 0 < a) (q : a ≤ b)
    (h : ∀ u : ℝ, a ≤ u → u ≤ b → cos (2*π/3*u) ≤ c) :
    (F (phase T) (b*T)-F (phase T) (a*T))*T/log T ≤
      c*((Z-M (a*T))*T/log T - (Z-M (b*T))*T/log T) := by
  have ht := zero_lt_one.trans t
  have i : 0 ≤ a*T := by positivity
  have j := mul_le_mul_of_nonneg_right q ht.le
  have g : F (phase T) (b*T)-F (phase T) (a*T) ≤ c*(M (b*T)-M (a*T)) := by
    rw [NativeSlotCancel.block _ _ _ i j,NativeSlotTail.add _ _ i j,add_sub_cancel_left]
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ρ hr
    simp only [Set.Finite.mem_toFinset,Zeta23.zerosIn,Set.mem_ofPred_eq] at hr
    have m := h (ρ.im/T) ((le_div_iff₀ ht).mpr hr.2.1.le) ((div_le_iff₀ ht).mpr hr.2.2)
    unfold kernel w phase

    exact le_trans (le_of_eq (by ring : _ = ((Zeta23.zeroMult ρ : ℝ)/(ρ.im^2+1/4))*cos (2*π/3*(ρ.im/T))))
      ((mul_le_mul_of_nonneg_left m (by positivity)).trans (le_of_eq (mul_comm _ _)))
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right g ht.le) (log_pos t).le).trans
    (le_of_eq (by ring))

theorem arc (x r : ℝ) (a : |x-π| ≤ r) (b : r ≤ π) : cos x ≤ -cos r := by
  have e := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) b a
  rw [cos_abs,cos_sub_pi] at e
  linarith

theorem near (b : ℝ) (p : 0 < b) :
    ∀ᶠ T : ℝ in atTop, |(Z-M (b*T))*T/log T - C/b| < C/10000 := by
  have h : 0 < C/10000 := by unfold C; positivity
  simpa [Real.dist_eq] using (Metric.tendsto_nhds.mp (far b p) _ h)

set_option maxHeartbeats 2000000 in
theorem negative : ∀ᶠ T : ℝ in atTop, (G (phase T)-F (phase T) T)*T/log T < -C/100 := by
  filter_upwards [eventually_gt_atTop 1,near (1) (by norm_num),
    near (5/4) (by norm_num),
    near (7/4) (by norm_num),
    near (2) (by norm_num),
    near (9/4) (by norm_num),
    near (5/2) (by norm_num),
    near (7/2) (by norm_num),
    near (15/4) (by norm_num),
    near (4) (by norm_num),
    near (5) (by norm_num),
    near (21/4) (by norm_num)] with T t a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
  have s0 := segment T (1) (5/4) (-1/2) t (by norm_num) (by norm_num) (by
    intro u l h
    have m := mul_le_mul_of_nonneg_left l pi_pos.le
    have n := mul_le_mul_of_nonneg_left h pi_pos.le
    apply (arc _ (π/3) (by rw [abs_le]; constructor <;> linarith only [m,n,pi_pos]) (by linarith [pi_pos])).trans
    norm_num [cos_pi_sub,cos_pi_div_three])
  have s1 := segment T (5/4) (7/4) (-17/20) t (by norm_num) (by norm_num) (by
    intro u l h
    have m := mul_le_mul_of_nonneg_left l pi_pos.le
    have n := mul_le_mul_of_nonneg_left h pi_pos.le
    apply (arc _ (π/6) (by rw [abs_le]; constructor <;> linarith only [m,n,pi_pos]) (by linarith [pi_pos])).trans
    rw [cos_pi_div_six]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3),sqrt_nonneg 3])
  have s2 := segment T (7/4) (2) (-1/2) t (by norm_num) (by norm_num) (by
    intro u l h
    have m := mul_le_mul_of_nonneg_left l pi_pos.le
    have n := mul_le_mul_of_nonneg_left h pi_pos.le
    apply (arc _ (π/3) (by rw [abs_le]; constructor <;> linarith only [m,n,pi_pos]) (by linarith [pi_pos])).trans
    norm_num [cos_pi_sub,cos_pi_div_three])
  have s3 := segment T (2) (9/4) (0) t (by norm_num) (by norm_num) (by
    intro u l h
    have m := mul_le_mul_of_nonneg_left l pi_pos.le
    have n := mul_le_mul_of_nonneg_left h pi_pos.le
    apply (arc _ (π/2) (by rw [abs_le]; constructor <;> linarith only [m,n,pi_pos]) (by linarith [pi_pos])).trans
    norm_num [cos_pi_sub,cos_pi_div_three])
  have s4 := segment T (9/4) (5/2) (1/2) t (by norm_num) (by norm_num) (by
    intro u l h
    have m := mul_le_mul_of_nonneg_left l pi_pos.le
    have n := mul_le_mul_of_nonneg_left h pi_pos.le
    apply (arc _ (π-π/3) (by rw [abs_le]; constructor <;> linarith only [m,n,pi_pos]) (by linarith [pi_pos])).trans
    norm_num [cos_pi_sub,cos_pi_div_three])
  have s5 := segment T (5/2) (7/2) (1) t (by norm_num) (by norm_num) (by
    intro u l h
    exact cos_le_one _)
  have s6 := segment T (7/2) (15/4) (1/2) t (by norm_num) (by norm_num) (by
    intro u l h
    have m := mul_le_mul_of_nonneg_left l pi_pos.le
    have n := mul_le_mul_of_nonneg_left h pi_pos.le
    rw [← cos_sub_two_pi]
    apply (arc _ (π-π/3) (by rw [abs_le]; constructor <;> linarith only [m,n,pi_pos]) (by linarith [pi_pos])).trans
    norm_num [cos_pi_sub,cos_pi_div_three])
  have s7 := segment T (15/4) (4) (0) t (by norm_num) (by norm_num) (by
    intro u l h
    have m := mul_le_mul_of_nonneg_left l pi_pos.le
    have n := mul_le_mul_of_nonneg_left h pi_pos.le
    rw [← cos_sub_two_pi]
    apply (arc _ (π/2) (by rw [abs_le]; constructor <;> linarith only [m,n,pi_pos]) (by linarith [pi_pos])).trans
    norm_num [cos_pi_sub,cos_pi_div_three])
  have s8 := segment T (4) (5) (-1/2) t (by norm_num) (by norm_num) (by
    intro u l h
    have m := mul_le_mul_of_nonneg_left l pi_pos.le
    have n := mul_le_mul_of_nonneg_left h pi_pos.le
    rw [← cos_sub_two_pi]
    apply (arc _ (π/3) (by rw [abs_le]; constructor <;> linarith only [m,n,pi_pos]) (by linarith [pi_pos])).trans
    norm_num [cos_pi_sub,cos_pi_div_three])
  have s9 := segment T (5) (21/4) (0) t (by norm_num) (by norm_num) (by
    intro u l h
    have m := mul_le_mul_of_nonneg_left l pi_pos.le
    have n := mul_le_mul_of_nonneg_left h pi_pos.le
    rw [← cos_sub_two_pi]
    apply (arc _ (π/2) (by rw [abs_le]; constructor <;> linarith only [m,n,pi_pos]) (by linarith [pi_pos])).trans
    norm_num [cos_pi_sub,cos_pi_div_three])
  have z := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (abs_le.mp (NativeSlotWave.bound (phase T) (21/4*T))).2 (zero_lt_one.trans t).le) (log_pos t).le
  have cp : 0 < C := by unfold C; positivity
  simp only [abs_lt,one_mul,sub_mul,sub_div] at *
  linarith

theorem pick (T : ℝ) (t : 1 < T)
    (h : (G (phase T)-F (phase T) T)*T/log T < -C/100) :
    ∃ y : ℝ, 0 < y ∧ y ≤ phase T ∧ (G y-F y T)*T/log T = -C/100 := by
  let e (x : ℝ) := (G x-F x T)*T/log T
  have c : Continuous G := NativeSlotEndpoint.uniform.continuous
    (Eventually.frequently (Eventually.of_forall fun s => by unfold F; fun_prop))
  have g : Continuous e := by unfold e F; fun_prop
  have f : F 0 = M := by funext s; simp [F,M,mass]
  have z : G 0 = Z := tendsto_nhds_unique (NativeSlotWave.limit 0) (by rw [f]; exact converges)
  have tp := zero_lt_one.trans t
  have u : -C/100 < e 0 := by
    unfold e
    rw [z,f]
    have m := (abs_nonneg _).trans (NativeSlotWave.bound 0 T)
    have cp : 0 < C := by unfold C; positivity
    have l := log_pos t
    exact lt_of_lt_of_le (by linarith : -C/100 < 0) (by positivity)
  obtain ⟨y,hy,r⟩ := intermediate_value_Icc' (show 0 ≤ phase T by unfold phase; positivity)
    g.continuousOn (show -C/100 ∈ Set.Icc (e (phase T)) (e 0) from ⟨h.le,u.le⟩)
  refine ⟨y,lt_of_le_of_ne hy.1 ?_,hy.2,r⟩
  intro a
  rw [← a] at r
  exact u.ne r.symm

open NativeSlotHeightLaw NativeSlotPrimeSeries

theorem signedLimit (rh : RiemannHypothesis) (h T : ℕ → ℝ) (d : ℝ)
    (q : 0 < d) (b : ∀ n, 0 < h n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) :
    ∃ y : ℕ → ℝ, (∀ n, 0 < y n) ∧
      Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (full (y n) (h n) - finite (y n) (h n) (T n))/h n)
        atTop (𝓝 (-1/(1800*π*d))) := by
  classical
  let P (n : ℕ) := 1 < T n ∧ (G (phase (T n))-F (phase (T n)) (T n))*T n/log (T n) < -C/100
  have ev : ∀ᶠ n in atTop, P n := ht.eventually ((eventually_gt_atTop 1).and negative)
  have sel (n : ℕ) : ∃ x : ℝ, 0 < x ∧ (P n → x ≤ phase (T n) ∧
      (G x-F x (T n))*T n/log (T n) = -C/100) := by
    by_cases p : P n
    · obtain ⟨x,l,u,e⟩ := pick _ p.1 p.2
      exact ⟨x,l,fun _ => ⟨u,e⟩⟩
    exact ⟨1,one_pos,fun a => (p a).elim⟩
  choose y a r using sel
  have hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ ((tendsto_const_nhds (x := 2*π/3)).div_atTop (tendsto_log_atTop.comp ht))
    · filter_upwards [ev] with n hn
      exact div_nonneg (mul_nonneg (a n).le (zero_lt_one.trans hn.1).le) (log_pos hn.1).le
    filter_upwards [ev] with n hn
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (zero_lt_one.trans hn.1)).mp (r n hn).1)
      (log_pos hn.1).le
  have j := (tendsto_const_nhds (x := 2*(-C/100))).div hh q.ne'
  rw [show -1/(1800*π*d) = (2*(-C/100)/d)/18 by unfold C; ring]
  refine ⟨y,a,hy,NativeSlotEndpoint.transfer rh y h T _ d q a b ht hy ?_ hh⟩
  apply j.congr'
  filter_upwards [ev] with n hn
  rw [← (r n hn).2,NativeSlotPrimeHalf.twice rh _ (a n)]
  have t := zero_lt_one.trans hn.1
  have l := log_pos hn.1
  have k := b n
  simp only [Pi.div_apply]
  field_simp

#print axioms signedLimit
#print axioms pick
#print axioms negative
end
end NativeSlotNegative
