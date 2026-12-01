import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace DraftLogJumpRounding

noncomputable section
set_option autoImplicit false

open MeasureTheory

/-- The primitive of the counting density, anchored at eight. -/
def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in (8 : ℝ)..x, f t / Real.log t

/-- The jump at an integer is the corresponding increment of the rounded primitive. -/
def coefficient (G : ℝ → ℝ) (n : ℕ) : ℝ :=
  if 9 ≤ n then ((⌊G (n : ℝ)⌋ - ⌊G ((n - 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) else 0

/-- The exact log-weighted count at a real cutoff. -/
def logCount (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, Real.log (n : ℝ) * c n

private def prefixCount (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n

private theorem log_pos_of_eight_le {x : ℝ} (hx : 8 ≤ x) : 0 < Real.log x :=
  Real.log_pos ((by norm_num : (1 : ℝ) < 8).trans_le hx)

private theorem density_continuousOn {f : ℝ → ℝ}
    (hc : ContinuousOn f (Set.Ici (8 : ℝ))) :
    ContinuousOn (fun t => f t / Real.log t) (Set.Ici (8 : ℝ)) := by
  apply hc.div
  · intro t ht
    exact (Real.continuousAt_log (by linarith [Set.mem_Ici.mp ht])).continuousWithinAt
  · intro t ht
    exact (log_pos_of_eight_le ht).ne'

@[simp] theorem primitive_at_eight (f : ℝ → ℝ) : primitive f 8 = 0 := by
  simp [primitive]

private theorem primitive_increment {f : ℝ → ℝ}
    (hc : ContinuousOn (fun t => f t / Real.log t) (Set.Ici (8 : ℝ)))
    (hf : ∀ t : ℝ, 8 ≤ t → 0 ≤ f t / Real.log t ∧ f t / Real.log t ≤ 1)
    {x y : ℝ} (hx : 8 ≤ x) (hxy : x ≤ y) :
    0 ≤ primitive f y - primitive f x ∧ primitive f y - primitive f x ≤ y - x := by
  have hint {a b : ℝ} (ha : 8 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => f t / Real.log t) volume a b :=
    (hc.mono (fun _ ht => ha.trans ht.1)).intervalIntegrable_of_Icc hab
  have hdiff : primitive f y - primitive f x = ∫ t in x..y, f t / Real.log t :=
    intervalIntegral.integral_interval_sub_left (hint le_rfl (hx.trans hxy)) (hint le_rfl hx)
  rw [hdiff]
  refine ⟨intervalIntegral.integral_nonneg hxy (fun t ht => (hf t (hx.trans ht.1)).1), ?_⟩
  have hupper : (∫ t in x..y, f t / Real.log t) ≤ ∫ _ in x..y, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hxy (hint hx hxy) intervalIntegrable_const
      (fun t ht => (hf t (hx.trans ht.1)).2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_one] using hupper

theorem coefficient_eq_zero (G : ℝ → ℝ) {n : ℕ} (hn : n ≤ 8) : coefficient G n = 0 := by
  rw [coefficient, if_neg (by omega)]

private theorem coefficient_binary {G : ℝ → ℝ}
    (hG : ∀ ⦃s t : ℝ⦄, 8 ≤ s → s ≤ t → 0 ≤ G t - G s ∧ G t - G s ≤ t - s)
    (n : ℕ) : coefficient G n = 0 ∨ coefficient G n = 1 := by
  by_cases hn : 9 ≤ n
  · have hprev : (8 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (8 : ℕ) ≤ n - 1 by omega)
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    have hstep : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n = (n - 1) + 1 by omega)
    obtain ⟨hlower, hupper⟩ := hG hprev hle
    have hlo : ⌊G ((n - 1 : ℕ) : ℝ)⌋ ≤ ⌊G (n : ℝ)⌋ :=
      Int.floor_mono (sub_nonneg.mp hlower)
    have hhi : ⌊G (n : ℝ)⌋ ≤ ⌊G ((n - 1 : ℕ) : ℝ)⌋ + 1 := by
      have h : G (n : ℝ) ≤ G ((n - 1 : ℕ) : ℝ) + 1 :=
        by linarith only [hupper, hstep]
      simpa only [Int.floor_add_one] using Int.floor_mono h
    have hd : (⌊G (n : ℝ)⌋ - ⌊G ((n - 1 : ℕ) : ℝ)⌋ : ℤ) = 0 ∨
        (⌊G (n : ℝ)⌋ - ⌊G ((n - 1 : ℕ) : ℝ)⌋ : ℤ) = 1 := by omega
    rcases hd with hd | hd
    · left
      simp only [coefficient, if_pos hn, hd, Int.cast_zero]
    · right
      simp only [coefficient, if_pos hn, hd, Int.cast_one]
  · exact Or.inl (coefficient_eq_zero G (by omega))

private theorem sum_coefficient {G : ℝ → ℝ} (hG8 : G 8 = 0) (m : ℕ) (hm : 8 ≤ m) :
    (∑ n ∈ Finset.Icc 0 m, coefficient G n) = (⌊G (m : ℝ)⌋ : ℝ) := by
  refine Nat.le_induction ?_ ?_ m hm
  · have hz : (∑ n ∈ Finset.Icc 0 8, coefficient G n) = 0 :=
      Finset.sum_eq_zero (fun n hn => coefficient_eq_zero G (Finset.mem_Icc.mp hn).2)
    simpa [hG8] using hz
  · intro k hk ih
    have hnext : 9 ≤ k + 1 := by omega
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (k + 1)), ih, coefficient, if_pos hnext,
      show k + 1 - 1 = k by omega, Int.cast_sub]
    ring

private theorem abs_prefix_error {G : ℝ → ℝ} (hG8 : G 8 = 0)
    (hG : ∀ ⦃s t : ℝ⦄, 8 ≤ s → s ≤ t → 0 ≤ G t - G s ∧ G t - G s ≤ t - s)
    (x : ℝ) (hx : 8 ≤ x) : |prefixCount (coefficient G) x - G x| ≤ 2 := by
  have hm : 8 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hm8 : (8 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hm
  have hmx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
  have hcut : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  obtain ⟨hlower, hupper⟩ := hG hm8 hmx
  have hfloor := Int.floor_le (G (⌊x⌋₊ : ℝ))
  have hfloor' := Int.lt_floor_add_one (G (⌊x⌋₊ : ℝ))
  rw [prefixCount, sum_coefficient hG8 _ hm]
  exact abs_le.mpr ⟨by linarith only [hupper, hfloor', hcut], by linarith only [hlower, hfloor]⟩

private theorem logCount_abel (c : ℕ → ℝ) (hc : ∀ n ≤ 8, c n = 0)
    {x : ℝ} (hx : 8 ≤ x)
    (hd : ∀ t ∈ Set.Icc (8 : ℝ) x, HasDerivAt Real.log t⁻¹ t)
    (hi : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Icc 8 x)) :
    logCount c x = Real.log x * prefixCount c x -
      ∫ t in (8 : ℝ)..x, t⁻¹ * prefixCount c t := by
  have hfloor8 : ⌊(8 : ℝ)⌋₊ = 8 := by simp
  have hzero : (∑ n ∈ Finset.Icc 0 8, c n) = 0 := by
    exact Finset.sum_eq_zero (fun n hn => hc n (Finset.mem_Icc.mp hn).2)
  have hsum :
      (∑ n ∈ Finset.Ioc 8 ⌊x⌋₊, Real.log (n : ℝ) * c n) = logCount c x := by
    unfold logCount
    apply Finset.sum_subset
    · intro n hn
      have hnx := (Finset.mem_Ioc.mp hn).2
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le n, hnx⟩
    · intro n hn hn'
      have hnx := (Finset.mem_Icc.mp hn).2
      have hn8 : n ≤ 8 :=
        le_of_not_gt (fun h => hn' (Finset.mem_Ioc.mpr ⟨h, hnx⟩))
      simp only [hc n hn8, mul_zero]
  have habel := sum_mul_eq_sub_sub_integral_mul (c := c) (f := Real.log)
    (by norm_num : (0 : ℝ) ≤ 8) hx (fun t ht => (hd t ht).differentiableAt)
    (by simpa only [Real.deriv_log'] using hi)
  rw [← hsum]
  simpa only [hfloor8, hzero, mul_zero, sub_zero, Real.deriv_log,
    ← intervalIntegral.integral_of_le hx, prefixCount] using habel

private theorem logCount_coefficient_error {F f : ℝ → ℝ}
    (hF : ∀ t : ℝ, 8 ≤ t → HasDerivAt F (f t) t)
    (hf : ContinuousOn f (Set.Ici (8 : ℝ)))
    (hρ : ContinuousOn (fun t => f t / Real.log t) (Set.Ici (8 : ℝ)))
    (hclose : ∀ t : ℝ, 8 ≤ t →
      |prefixCount (coefficient (primitive f)) t - primitive f t| ≤ 2)
    (x : ℝ) (hx : 8 ≤ x) :
    |logCount (coefficient (primitive f)) x - F x| ≤ |F 8| + 4 * Real.log x := by
  let G := primitive f
  let c := coefficient G
  change |logCount c x - F x| ≤ |F 8| + 4 * Real.log x
  have hpos (t : ℝ) (ht : t ∈ Set.Icc (8 : ℝ) x) : 0 < t :=
    (by norm_num : (0 : ℝ) < 8).trans_le ht.1
  have hlogDeriv (t : ℝ) (ht : t ∈ Set.Icc (8 : ℝ) x) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (hpos t ht).ne'
  have hlogCont : ContinuousOn Real.log (Set.Icc (8 : ℝ) x) :=
    fun t ht => (hlogDeriv t ht).continuousAt.continuousWithinAt
  have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Set.Icc 8 x) :=
    continuousOn_id.inv₀ (fun t ht => (hpos t ht).ne')
  have hinvInt : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 8 x :=
    hinv.intervalIntegrable_of_Icc hx
  have hρInt : IntervalIntegrable (fun t => f t / Real.log t) volume 8 x :=
    (hρ.mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hx
  have hGCont : ContinuousOn G (Set.uIcc (8 : ℝ) x) :=
    intervalIntegral.continuousOn_primitive_interval' hρInt Set.left_mem_uIcc
  have hρOpen : ContinuousOn (fun t => f t / Real.log t) (Set.Ioi (8 : ℝ)) :=
    hρ.mono Set.Ioi_subset_Ici_self
  have hGDeriv (t : ℝ) (ht : 8 < t) : HasDerivAt G (f t / Real.log t) t :=
    intervalIntegral.integral_hasDerivAt_right
      ((hρ.mono (fun _ hu => hu.1)).intervalIntegrable_of_Icc ht.le)
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hρOpen t ht)
      (hρOpen.continuousAt (isOpen_Ioi.mem_nhds ht))
  have hFInt : (∫ t in (8 : ℝ)..x, f t) = F x - F 8 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hF t (show t ∈ Set.Icc (8 : ℝ) x from Set.uIcc_of_le hx ▸ ht).1)
      ((hf.mono (fun _ ht => ht.1)).intervalIntegrable_of_Icc hx)
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := Real.log) (u' := fun t : ℝ => t⁻¹) (v := G) (v' := fun t => f t / Real.log t)
    ((Set.uIcc_of_le hx).symm ▸ hlogCont) hGCont
    (fun t ht => hlogDeriv t
      (Set.Ioo_subset_Icc_self (by simpa only [min_eq_left hx, max_eq_right hx] using ht)))
    (fun t ht => hGDeriv t (by simpa only [min_eq_left hx] using ht.1))
    hinvInt hρInt
  have hw : (∫ t in (8 : ℝ)..x, Real.log t * (f t / Real.log t)) =
      ∫ t in (8 : ℝ)..x, f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc (8 : ℝ) x := Set.uIcc_of_le hx ▸ ht
    change Real.log t * (f t / Real.log t) = f t
    rw [mul_comm (Real.log t), div_mul_cancel₀ _ (log_pos_of_eight_le ht'.1).ne']
  have hG8 : G 8 = 0 := primitive_at_eight f
  rw [hw, hFInt, hG8, mul_zero, sub_zero] at hparts
  have habel := logCount_abel c (fun _ hn => coefficient_eq_zero G hn) hx
    hlogDeriv hinv.integrableOn_Icc
  have hPInt : IntervalIntegrable (fun t => t⁻¹ * prefixCount c t) volume 8 x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx).2
      (integrableOn_mul_sum_Icc c (by norm_num : (0 : ℝ) ≤ 8) hinv.integrableOn_Icc)
  have hGInt : IntervalIntegrable (fun t => t⁻¹ * G t) volume 8 x :=
    hinvInt.mul_continuousOn hGCont
  have herrInt : IntervalIntegrable (fun t => t⁻¹ * (prefixCount c t - G t)) volume 8 x := by
    simpa only [mul_sub] using hPInt.sub hGInt
  have hcenter : logCount c x - (F x - F 8) =
      Real.log x * (prefixCount c x - G x) -
        ∫ t in (8 : ℝ)..x, t⁻¹ * (prefixCount c t - G t) := by
    rw [habel, hparts]
    simp only [mul_sub, intervalIntegral.integral_sub hPInt hGInt]
    ring
  have hboundary : |Real.log x * (prefixCount c x - G x)| ≤ 2 * Real.log x := by
    have hlogx := (log_pos_of_eight_le hx).le
    rw [abs_mul, abs_of_nonneg hlogx, mul_comm (2 : ℝ) (Real.log x)]
    exact mul_le_mul_of_nonneg_left (hclose x hx) hlogx
  have hinvFTC : (∫ t in (8 : ℝ)..x, t⁻¹) = Real.log x - Real.log 8 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hlogDeriv t (Set.uIcc_of_le hx ▸ ht)) hinvInt
  have hintegral : |∫ t in (8 : ℝ)..x, t⁻¹ * (prefixCount c t - G t)| ≤ 2 * Real.log x := by
    calc
      _ ≤ ∫ t in (8 : ℝ)..x, |t⁻¹ * (prefixCount c t - G t)| :=
        intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in (8 : ℝ)..x, 2 * t⁻¹ := by
        refine intervalIntegral.integral_mono_on hx herrInt.abs (hinvInt.const_mul 2) ?_
        intro t ht
        have ht0 := inv_nonneg.mpr (hpos t ht).le
        rw [abs_mul, abs_of_nonneg ht0, mul_comm (2 : ℝ) (t⁻¹)]
        exact mul_le_mul_of_nonneg_left (hclose t ht.1) ht0
      _ = 2 * (Real.log x - Real.log 8) := by
        rw [intervalIntegral.integral_const_mul, hinvFTC]
      _ ≤ _ := by linarith only [log_pos_of_eight_le (le_rfl : (8 : ℝ) ≤ 8)]
  have hcenterBound : |logCount c x - (F x - F 8)| ≤ 4 * Real.log x := by
    rw [hcenter]
    exact (abs_sub _ _).trans (by linarith only [hboundary, hintegral])
  calc
    |logCount c x - F x| = |(logCount c x - (F x - F 8)) - F 8| := by
      congr 1
      ring
    _ ≤ |logCount c x - (F x - F 8)| + |F 8| := abs_sub _ _
    _ ≤ |F 8| + 4 * Real.log x := by linarith only [hcenterBound]

/-- Rounding the primitive gives binary coefficients and a uniform logarithmic error at
every real cutoff at least eight. -/
theorem exists_binary_log_count {F f : ℝ → ℝ}
    (hF : ∀ t : ℝ, 8 ≤ t → HasDerivAt F (f t) t)
    (hf : ContinuousOn f (Set.Ici (8 : ℝ)))
    (hρ : ∀ t : ℝ, 8 ≤ t → 0 ≤ f t / Real.log t ∧ f t / Real.log t ≤ 1) :
    ∃ c : ℕ → ℝ, (∀ n, c n = 0 ∨ c n = 1) ∧
      (∀ n ≤ 8, c n = 0) ∧
      ∀ x : ℝ, 8 ≤ x → |logCount c x - F x| ≤ |F 8| + 4 * Real.log x := by
  have hcont := density_continuousOn hf
  have hstep ⦃s t : ℝ⦄ (hs : 8 ≤ s) (hst : s ≤ t) :
      0 ≤ primitive f t - primitive f s ∧ primitive f t - primitive f s ≤ t - s :=
    primitive_increment hcont hρ hs hst
  refine ⟨coefficient (primitive f), coefficient_binary hstep,
    fun _ hn => coefficient_eq_zero _ hn, ?_⟩
  exact logCount_coefficient_error hF hf hcont (abs_prefix_error (primitive_at_eight f) hstep)

end
end DraftLogJumpRounding

#print axioms DraftLogJumpRounding.exists_binary_log_count
