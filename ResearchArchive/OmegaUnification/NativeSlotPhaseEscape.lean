import NativeSlotEndpoint
namespace NativeSlotPhaseEscape
open Real Filter NativeSlotWave NativeSlotWaveBound NativeSlotHeightLaw NativeSlotPrimeSeries
open scoped Topology
noncomputable section

theorem escape (T x : ℕ → ℝ) (a : ∀ n, 0 < x n)
    (ht : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => x n*T n/log (T n)) atTop (𝓝 0))
    (big : Tendsto (fun n => x n*T n) atTop atTop) :
    Tendsto (fun n => (G (x n)-F (x n) (T n))*T n/log (T n)) atTop (𝓝 0) := by
  obtain ⟨B,K,_,_,h⟩ := NativeSlotWaveBound.uniform
  have q : Tendsto (fun t : ℝ => (log t)^2/t) atTop (𝓝 0) := by
    simpa using (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  have l := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_log_atTop.comp ht)
  have r := (l.const_mul (log 2)).add_const 1
  have j := ((((l.pow 2).const_mul B).add ((r.pow 2).const_mul K)).mul
    ((l.const_mul 3).add hx)).mul (q.comp ht)
  have v := (j.add (((r.const_mul 4).add l).div_atTop big)).const_mul 4
  simp only [mul_zero,add_zero] at v
  apply squeeze_zero_norm' _ v
  filter_upwards [ht.eventually h,ht.eventually (eventually_gt_atTop 1)] with n u t
  have p := zero_lt_one.trans t
  have k := log_pos t
  have y := a n
  rw [norm_eq_abs,abs_div,abs_mul,abs_of_pos p,abs_of_pos k]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (u _ y) p.le) k.le).trans ?_
  simp only [Function.comp_apply]
  unfold H
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) p.ne']
  apply le_of_eq
  field_simp

theorem window (rh : RiemannHypothesis) (T y h : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (a : ∀ n, 0 < y n) (b : ∀ n, 0 < h n)
    (ht : Tendsto T atTop atTop)
    (hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0))
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (big : Tendsto (fun n => y n*T n) atTop atTop) :
    Tendsto (fun n => (full (y n) (h n)-finite (y n) (h n) (T n))/h n) atTop (𝓝 0) := by
  have l := ((escape T y a ht hy big).const_mul 2).div hh p.ne'
  rw [mul_zero,zero_div] at l
  have j : Tendsto (fun n => (prime (y n)-2*F (y n) (T n))/h n) atTop (𝓝 0) := by
    apply l.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
    have t := zero_lt_one.trans hn
    have k := log_pos hn
    have m := b n
    simp only [Pi.div_apply]
    rw [NativeSlotPrimeHalf.twice rh _ (a n)]
    field_simp
  simpa using NativeSlotEndpoint.transfer rh y h T 0 d p a b ht hy j hh

theorem bounded (rh : RiemannHypothesis) (T y h : ℕ → ℝ) (d L : ℝ)
    (p : 0 < d) (a : ∀ n, 0 < y n) (b : ∀ n, 0 < h n)
    (ht : Tendsto T atTop atTop)
    (hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0))
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (w : Tendsto (fun n => (full (y n) (h n)-finite (y n) (h n) (T n))/h n) atTop (𝓝 L))
    (ne : L ≠ 0) : BddAbove (Set.range (fun n => y n*T n)) := by
  by_contra bad
  have ex (m : ℕ) : ∃ n : ℕ, m ≤ n ∧ (m : ℝ) < y n*T n := by
    obtain ⟨C,g⟩ := ((Set.finite_Iic m).image (fun n => y n*T n)).bddAbove
    obtain ⟨_,⟨n,rfl⟩,j⟩ := not_bddAbove_iff.mp bad (max C (m : ℝ))
    refine ⟨n,?_,(le_max_right _ _).trans_lt j⟩
    by_contra! e
    exact j.not_ge ((g ⟨n,e.le,rfl⟩).trans (le_max_left _ _))
  choose f hf u using ex
  have t : Tendsto f atTop atTop := tendsto_atTop_mono hf tendsto_id
  have r : Tendsto (fun n => y (f n)*T (f n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (u n).le) tendsto_natCast_atTop_atTop
  have z := window rh (T ∘ f) (y ∘ f) (h ∘ f) d p (fun n => a _) (fun n => b _)
    (ht.comp t) (hy.comp t) (hh.comp t) r
  exact ne (tendsto_nhds_unique (w.comp t) z)

#print axioms bounded
#print axioms window
#print axioms escape
end
end NativeSlotPhaseEscape
