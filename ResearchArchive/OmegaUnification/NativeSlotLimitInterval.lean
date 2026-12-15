import NativeSlotEndpoint
namespace NativeSlotLimitInterval
open Real Filter NativeSlotEndpoint NativeSlotCriticalHeight NativeSlotTail NativeSlotWave
open NativeSlotHeightLaw NativeSlotPrimeSeries
open scoped Topology
noncomputable section

theorem diagonal (P : ℕ → ℕ → Prop) (h : ∀ m, ∀ᶠ n in atTop, P m n) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ᶠ n in atTop, P (f n) n := by
  classical
  let f (n : ℕ) := Nat.findGreatest (fun m => P m n) n
  refine ⟨f,tendsto_atTop.2 fun m => ?_,?_⟩
  · filter_upwards [eventually_ge_atTop m,h m] with n hn hp
    exact Nat.le_findGreatest hn hp
  · filter_upwards [h 0] with n hn
    apply Nat.findGreatest_spec (P := fun m => P m n) (Nat.zero_le n)
    exact hn


theorem zeroEnd (rh : RiemannHypothesis) (h T : ℕ → ℝ) (d : ℝ)
    (q : 0 < d) (b : ∀ n, 0 < h n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d)) :
    ∃ y : ℕ → ℝ, (∀ n, 0 < y n) ∧
      Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (full (y n) (h n) - finite (y n) (h n) (T n))/h n)
        atTop (𝓝 0) := by
  let e (m : ℕ) : ℝ := 1/(m+1 : ℝ)
  have ep (m : ℕ) : 0 < e m := by unfold e; positivity
  let z (m n : ℕ) := e m*h n
  have p (m n : ℕ) : 0 < z m n := mul_pos (ep m) (b n)
  let err (n : ℕ) (x : ℝ) := (full x (h n)-finite x (h n) (T n))/h n
  have w (m : ℕ) : ∀ᶠ n in atTop, |err n (z m n)| < e m := by
    have l : Tendsto (fun n => z m n*T n/log (T n)) atTop (𝓝 (e m*d)) := by
      simpa only [z,mul_assoc,mul_div_assoc] using hh.const_mul (e m)
    have g := (critical rh (z m) h T _ _ (mul_pos (ep m) q) q (p m) b ht l hh).abs
    rw [abs_zero] at g
    exact g.eventually_lt_const (ep m)
  obtain ⟨f,hf,hw⟩ := diagonal _ w
  have u : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have v := u.comp hf
  refine ⟨fun n => z (f n) n,fun n => p _ _,?_,?_⟩
  · simpa only [Function.comp_apply,z,mul_assoc,mul_div_assoc,zero_mul] using v.mul hh
  · apply squeeze_zero_norm' _ v
    filter_upwards [hw] with n hn
    exact hn.le


open NativeSlotCycle NativeSlotAllAngles NativeSlotPrimeArc

theorem interval (rh : RiemannHypothesis) (h T : ℕ → ℝ) (d : ℝ)
    (q : 0 < d) (b : ∀ n, 0 < h n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (t : ℝ) (p : 0 ≤ t) (r : t ≤ 1) :
    ∃ y : ℕ → ℝ, (∀ n, 0 < y n) ∧
      Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (full (y n) (h n) - finite (y n) (h n) (T n))/h n)
        atTop (𝓝 (t*(d⁻¹/π/18))) := by
  obtain ⟨u,a,hu,eu⟩ := zeroEnd rh h T d q b ht hh
  obtain ⟨v,c,hv,ev⟩ := boundary rh h T d q b ht hh
  let E (n : ℕ) (x : ℝ) := (full x (h n) - finite x (h n) (T n))/h n
  have cg : Continuous G := NativeSlotEndpoint.uniform.continuous
    (Eventually.frequently (Eventually.of_forall fun s => by unfold F; fun_prop))
  have ce (n : ℕ) : ContinuousOn (E n) (Set.uIcc (u n) (v n)) := by
    let g (x : ℝ) := ((∑ i : Fin 18, 2*G (x+i.val*h n)*alt i)/18 - finite x (h n) (T n))/h n
    have j : Continuous g := by unfold g finite F; fun_prop
    apply j.continuousOn.congr
    intro x hx
    have xp : 0 < x := (lt_min (a n) (c n)).trans_le hx.1
    unfold E g full
    rw [(spectral rh _ _ xp (b n).le).tsum_eq]
    have w (i : Fin 18) : sample x (h n) i = 2*G (x+i.val*h n) := by
      have := b n
      exact NativeSlotPrimeHalf.twice rh _ (by positivity)
    simp only [dot,w]
  have pick (n : ℕ) : ∃ x ∈ Set.uIcc (u n) (v n),
      E n x = (1-t)*E n (u n) + t*E n (v n) := by
    apply intermediate_value_uIcc (ce n)
    rcases le_total (E n (u n)) (E n (v n)) with l|l
    · rw [Set.uIcc_of_le l]
      constructor <;> nlinarith
    · rw [Set.uIcc_comm,Set.uIcc_of_le l]
      constructor <;> nlinarith
  choose y hy ey using pick
  have pos (n : ℕ) : 0 < y n := (lt_min (a n) (c n)).trans_le (hy n).1
  refine ⟨y,pos,?_,?_⟩
  · have s := hu.add hv
    rw [zero_add] at s
    apply squeeze_zero' _ _ s
    · filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
      exact div_nonneg (mul_nonneg (pos n).le (by linarith)) (log_pos hn).le
    filter_upwards [ht.eventually (eventually_gt_atTop 1)] with n hn
    rw [← add_div,← add_mul]
    have j : y n ≤ u n + v n := (hy n).2.trans (max_le (by linarith [c n]) (by linarith [a n]))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right j (by linarith)) (log_pos hn).le
  · have l := (eu.const_mul (1-t)).add (ev.const_mul t)
    rw [mul_zero,zero_add] at l
    exact l.congr' (Eventually.of_forall fun n => (ey n).symm)

#print axioms zeroEnd
#print axioms interval
end
end NativeSlotLimitInterval
