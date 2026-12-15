import NativeSlotUniform
namespace NativeSlotBlind
open Real Filter NativeSlotZoom NativeSlotUniform NativeSlotAdaptive NativeSlotProfileLimit
open scoped Topology
noncomputable section

theorem avoid (k : ℕ) (s : Fin k → S) (R : ℝ) (p : 1 ≤ R) :
    ∃ x : ℝ, 1 ≤ x ∧ x ≤ (R^2)^k ∧
      ∀ i, (s i:ℝ)*x ≤ 1/R ∨ R ≤ (s i:ℝ)*x := by
  have rp : 0 < R := by linarith
  have b : 1 ≤ R^2 := by nlinarith
  by_contra bad
  have hit (j : Fin (k+1)) : ∃ i : Fin k,
      1/R < (s i:ℝ)*(R^2)^j.val ∧ (s i:ℝ)*(R^2)^j.val < R := by
    by_contra! h
    apply bad
    refine ⟨_,one_le_pow₀ b (n := j.val),pow_le_pow_right₀ b (by omega),fun i => ?_⟩
    exact or_iff_not_imp_left.mpr (fun a => h i (lt_of_not_ge a))
  choose f hf using hit
  have sep (i j : Fin (k+1)) (l : i < j) (e : f i = f j) : False := by
    have v := (hf i).1
    rw [e] at v
    have t := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ b (show i.val+1 ≤ j.val from l)) (s (f j)).property.1.le
    rw [pow_succ,← mul_assoc] at t
    have z := mul_lt_mul_of_pos_right v (show 0 < R^2 by positivity)
    rw [show 1/R*R^2 = R by field_simp] at z
    exact (hf j).2.not_ge (z.le.trans t)
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with l|l|l
    · exact (sep i j l e).elim
    · exact l
    exact (sep j i l e.symm).elim
  simpa using Fintype.card_le_of_injective f inj

theorem invisible (R u : ℕ → ℝ) (t : Tendsto R atTop atTop)
    (a : ∀ n, 0 < u n) (b : ∀ n, u n ≤ 1/R n ∨ R n ≤ u n) :
    Tendsto (fun n => profile (u n)-profile (2*u n)) atTop (𝓝 0) := by
  let f (x : ℝ) := profile x-profile (2*x)
  have c : Continuous profile := NativeSlotProfileLimit.continuous
  have d : Continuous f := by unfold f; fun_prop
  have v : Tendsto f atTop (𝓝 0) := by
    simpa only [f,Function.comp_apply,id_eq,sub_zero] using NativeSlotDecay.limit.sub
      (NativeSlotDecay.limit.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2)))
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨δ,q,h⟩ := Metric.continuousAt_iff.mp (d.continuousAt (x := 0)) ε p
  obtain ⟨M,m⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp v ε p)
  filter_upwards [t.eventually (eventually_ge_atTop M),
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop t).eventually (gt_mem_nhds q)] with n l r
  rcases b n with w|w
  · have z := h (show dist (u n) 0 < δ by rw [Real.dist_eq,sub_zero,abs_of_pos (a n)]; exact w.trans_lt r)
    rw [show f 0 = 0 by simp [f]] at z
    exact z
  exact m _ (l.trans w)

theorem blind (rh : RiemannHypothesis) (k : ℕ) (s : ℕ → Fin k → S) :
    ∃ A : Run, (∀ n, 1/4 ≤ |gap A (twice A) n|) ∧
      ∀ i, Tendsto (fun n => readout A (s n i) n-readout (twice A) (s n i) n) atTop (𝓝 0) := by
  let R (n : ℕ) := (n:ℝ)+1
  have r (n : ℕ) : 1 ≤ R n := by unfold R; simp
  have p (n : ℕ) : 0 < R n := zero_lt_one.trans_le (r n)
  have t : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  choose x lo hi far using fun n => avoid k (s n) (R n) (r n)
  let L (n : ℕ) := (R n^2)^k * R n
  have lp (n : ℕ) : 0 < L n := by unfold L; have := p n; positivity
  have lt : Tendsto L atTop atTop := by
    apply tendsto_atTop_mono _ t
    intro n
    exact le_mul_of_one_le_left (p n).le (one_le_pow₀ (one_le_pow₀ (r n)))
  let T (n : ℕ) := exp (L n)
  have tp (n : ℕ) : 0 < T n := exp_pos _
  have xp (n : ℕ) := zero_lt_one.trans_le (lo n)
  let A : Run := {
    T := T
    h := fun n => L n/T n
    y := fun n => x n/T n
    d := 1
    p := one_pos
    a := fun n => div_pos (xp n) (tp n)
    b := fun n => div_pos (lp n) (tp n)
    ht := tendsto_exp_atTop.comp lt
    hh := by
      apply tendsto_const_nhds.congr
      intro n
      rw [div_mul_cancel₀ _ (tp n).ne']
      simp only [T,log_exp,div_self (lp n).ne']
    hy := by
      apply squeeze_zero' _ _ ((tendsto_const_nhds (x := (1:ℝ))).div_atTop t)
      · filter_upwards with n
        rw [div_mul_cancel₀ _ (tp n).ne']
        simp only [T,log_exp]
        exact (div_pos (xp n) (lp n)).le
      filter_upwards with n
      rw [div_mul_cancel₀ _ (tp n).ne']
      simp only [T,log_exp]
      rw [div_le_div_iff₀ (lp n) (p n),one_mul]
      exact mul_le_mul_of_nonneg_right (hi n) (p n).le
  }
  have e (n : ℕ) : phase A n = x n := div_mul_cancel₀ _ (tp n).ne'
  have f (n : ℕ) : phase (twice A) n = 2*x n := by
    rw [← e n]
    simp [phase,twice,mul_assoc]
  refine ⟨A,fun n => ?_,fun i => ?_⟩
  · unfold gap weight
    have := xp n
    rw [e,f,abs_div,abs_of_pos (xp n),abs_of_pos (by positivity : 0 < 2*x n),
      abs_of_pos (by positivity : 0 < 1+x n+2*x n),le_div_iff₀ (by positivity)]
    linarith [lo n,neg_le_abs (x n-2*x n)]
  have u := invisible R (fun n => (s n i:ℝ)*x n) t
    (fun n => mul_pos (s n i).property.1 (xp n)) (fun n => far n i)
  have z := ((varying rh A (fun n => s n i)).sub (varying rh (twice A) (fun n => s n i))).add u
  rw [sub_zero,add_zero] at z
  apply z.congr
  intro n
  rw [e,f,show (s n i:ℝ)*(2*x n) = 2*((s n i:ℝ)*x n) by ring]
  ring

#print axioms blind
#print axioms avoid
end
end NativeSlotBlind
