import NativeSlotLimitInterval
namespace NativeSlotSharpEndpoint
open NativeSlotCriticalHeight NativeSlotTail
open Real Filter NativeSlotPrimeArc NativeSlotPrimeSeries NativeSlotCycle NativeSlotAllAngles
open NativeSlotWave NativeSlotHeightLaw
open scoped Topology
noncomputable section

theorem residual (rh : RiemannHypothesis) (y h T : ℕ → ℝ) (d : ℝ)
    (q : 0 < d) (a : ∀ n, 0 < y n) (b : ∀ n, 0 < h n)
    (ht : Tendsto T atTop atTop)
    (hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0))
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) :
    Tendsto (fun n => (full (y n) (h n) - finite (y n) (h n) (T n))/h n -
      (prime (y n)-2*F (y n) (T n))/h n/18) atTop (𝓝 0) := by
  have big : Tendsto (fun n => h n*T n) atTop atTop := by
    apply (hh.pos_mul_atTop q (tendsto_log_atTop.comp ht)).congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n t
    exact div_mul_cancel₀ _ (log_pos t).ne'
  let x (i : Fin 18) (n : ℕ) := y n + i.val*h n
  have g (i : Fin 18) : Tendsto (fun n =>
      (prime (x i n)-2*F (x i n) (T n))/h n * alt i -
      (if i=0 then (prime (y n)-2*F (y n) (T n))/h n else 0)) atTop (𝓝 0) := by
    by_cases hi : i=0
    · subst i; simp [x,alt]
    simp only [hi,↓reduceIte,sub_zero]
    have ip : 0 < i.val := Fin.pos_of_ne_zero hi
    have l : Tendsto (fun n => x i n*T n/log (T n)) atTop (𝓝 (0+i.val*d)) := by
      simpa only [x,add_mul,add_div,mul_assoc,mul_div_assoc] using hy.add (hh.const_mul (i.val : ℝ))
    have u := (point rh (x i) h T _ (by positivity : 0 < 0+i.val*d)
      (fun n => by unfold x; have := a n; have := b n; positivity) b ht big l).mul_const (alt i)
    rwa [zero_mul] at u
  have r := (tendsto_finsetSum Finset.univ (fun i _ => g i)).div_const (18:ℝ)
  simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Finset.sum_const_zero,zero_div] at r
  apply r.congr'
  filter_upwards with n
  rw [sub_div]
  congr 1
  unfold full finite
  rw [(spectral rh _ _ (a n) (b n).le).tsum_eq]
  unfold dot sample
  rw [← sub_div,← Finset.sum_sub_distrib,div_right_comm _ 18]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _

  unfold x
  ring

def err (y h T : ℕ → ℝ) (n : ℕ) :=
  (full (y n) (h n) - finite (y n) (h n) (T n))/h n

theorem sharp (rh : RiemannHypothesis) (h T : ℕ → ℝ) (d : ℝ)
    (q : 0 < d) (b : ∀ n, 0 < h n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) (L : ℝ) :
    (∃ y : ℕ → ℝ, (∀ n, 0 < y n) ∧
      Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0) ∧
      Tendsto (fun n => |err y h T n|) atTop (𝓝 L)) ↔ L ∈ Set.Icc 0 (d⁻¹/π/18) := by
  constructor
  · rintro ⟨y,a,hy,l⟩
    refine ⟨ge_of_tendsto l (Eventually.of_forall fun n => abs_nonneg _),?_⟩
    have w : Tendsto (fun n => log (T n)/(T n*h n)) atTop (𝓝 d⁻¹) := by
      simpa only [inv_div,mul_comm] using hh.inv₀ q.ne'
    have e := ((residual rh y h T d q a b ht hy hh).abs).add
      ((envelope T h _ ht w).div_const 18)
    rw [abs_zero,zero_add] at e
    apply le_of_tendsto_of_tendsto l e
    filter_upwards with n
    unfold err
    let x := (prime (y n)-2*F (y n) (T n))/h n/18
    have g : |x| ≤ 2*(Z-M (T n))/h n/18 := by
      unfold x
      rw [abs_div,abs_div,abs_of_pos (b n),abs_of_pos (show (0:ℝ)<18 by norm_num)]
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
        (NativeSlotPrimeHalf.truncation rh _ _ (a n)) (b n).le) (by norm_num)
    have j := abs_sub_le (err y h T n) x 0
    rw [sub_zero,sub_zero] at j
    exact j.trans (add_le_add le_rfl g)
  · rintro ⟨p,r⟩
    have m : 0 < d⁻¹/π/18 := by positivity
    obtain ⟨y,a,hy,l⟩ := NativeSlotLimitInterval.interval rh h T d q b ht hh
      (L/(d⁻¹/π/18)) (div_nonneg p m.le) ((div_le_one m).mpr r)
    rw [div_mul_cancel₀ _ m.ne'] at l
    refine ⟨y,a,hy,?_⟩
    simpa only [err,abs_of_nonneg p] using l.abs

#print axioms sharp
#print axioms residual
end
end NativeSlotSharpEndpoint
