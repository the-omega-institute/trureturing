/- GID: D5/S3/Quantum/AURICOmega/LabelledQubit/Occupation
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/LabelledQubit/Occupation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform empirical row frequencies force the squared radius to vanish in Cesàro mean. -/

import D5.S3.Quantum.AURICOmega.LabelledQubit.Dynamics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Pathwise occupation of the critical labelled qubit

The argument follows the pathwise normalization identity in
`critical-qubit-radius.md`, “A pathwise identity and the time average.”
It uses the empirical frequencies of the acting rows.
-/

namespace D5.S3.Quantum.AURICOmega.LabelledQubit

open Filter Finset
open scoped Topology

noncomputable section

private theorem attenuation_bounds (j i : Row) :
    1 / 8 ≤ attenuation j i ∧ attenuation j i ≤ 1 := by
  unfold attenuation
  split <;> norm_num

private theorem dampedSq_bounds (j : Row) {q : Population} (hq : ∀ i, 0 ≤ q i) :
    0 ≤ dampedSq j q ∧ radiusSq q / 8 ≤ dampedSq j q ∧ dampedSq j q ≤ radiusSq q := by
  have hlo : radiusSq q / 8 ≤ dampedSq j q := by
    unfold radiusSq dampedSq
    rw [div_eq_mul_inv, sum_mul]
    exact sum_le_sum fun i _ => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using (attenuation_bounds j i).1) (hq i)
  have hhi : dampedSq j q ≤ radiusSq q := by
    apply sum_le_sum
    intro i _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (attenuation_bounds j i).2 (hq i)
  exact ⟨(div_nonneg (sum_nonneg fun i _ => hq i) (by norm_num)).trans hlo, hlo, hhi⟩

private theorem radiusSq_beat (j : Row) (q : Population) :
    radiusSq (beat j q) = 4 * dampedSq j q / (1 + dampedSq j q) ^ 2 := by
  unfold radiusSq dampedSq beat
  simp_rw [div_eq_mul_inv]
  rw [mul_sum, sum_mul]
  simp only [mul_assoc, dampedSq]

/-- Logarithm of the unnormalized squared multiplier of coordinate `i`. -/
private def logAmplification (rows : ℕ → Row) (i : Row) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, Real.log (4 * attenuation (rows t) i)

private def freePopulation (rows : ℕ → Row) (q : Population) (n : ℕ) : Population :=
  fun i => q i * Real.exp (logAmplification rows i n)

/-- Product of the squared normalization factors along the actual orbit. -/
private def normalizerSq (rows : ℕ → Row) (q : Population) (n : ℕ) : ℝ :=
  ∏ t ∈ range n, (1 + dampedSq (rows t) (orbit rows q t)) ^ 2

private theorem normalizerSq_succ (rows : ℕ → Row) (q : Population) (n : ℕ) :
    normalizerSq rows q (n + 1) =
      normalizerSq rows q n * (1 + dampedSq (rows n) (orbit rows q n)) ^ 2 :=
  prod_range_succ _ _

private theorem normalizerSq_pos (rows : ℕ → Row) {q : Population} (hq : physical q) (n : ℕ) :
    0 < normalizerSq rows q n := by
  apply prod_pos
  intro t _
  have hb := (dampedSq_bounds (rows t) (orbit_physical_support rows hq t).1.1).1
  positivity

private theorem normalizerSq_mul_orbit (rows : ℕ → Row) {q : Population} (hq : physical q)
    (n : ℕ) (i : Row) :
    normalizerSq rows q n * orbit rows q n i = freePopulation rows q n i := by
  induction n with
  | zero => simp [normalizerSq, orbit, freePopulation, logAmplification]
  | succ n ih =>
    have ha : 0 < 4 * attenuation (rows n) i :=
      mul_pos (by norm_num) ((by norm_num : (0 : ℝ) < 1 / 8).trans_le
        (attenuation_bounds (rows n) i).1)
    have hb := (dampedSq_bounds (rows n) (orbit_physical_support rows hq n).1.1).1
    have hd : 0 < 1 + dampedSq (rows n) (orbit rows q n) := by positivity
    rw [normalizerSq_succ, orbit, beat]
    change _ = q i * Real.exp (logAmplification rows i (n + 1))
    rw [show logAmplification rows i (n + 1) = logAmplification rows i n +
        Real.log (4 * attenuation (rows n) i) from sum_range_succ _ _,
      Real.exp_add, Real.exp_log ha, ← mul_assoc]
    change _ = freePopulation rows q n i * _
    rw [← ih]
    field_simp

private theorem normalizerSq_growth_le (rows : ℕ → Row) {q : Population} (hq : physical q)
    (n : ℕ) :
    normalizerSq rows q (n + 1) ≤ normalizerSq rows q n +
      radiusSq (freePopulation rows q (n + 1)) := by
  let b := dampedSq (rows n) (orbit rows q n)
  have horbit := (orbit_physical_support rows hq n).1
  obtain ⟨hb0, _, hb_le⟩ := dampedSq_bounds (rows n) horbit.1
  have hb1 : b ≤ 1 := hb_le.trans horbit.2
  have hd : 0 < (1 + b) ^ 2 := by change 0 ≤ b at hb0; positivity
  have hfree : radiusSq (freePopulation rows q (n + 1)) =
      normalizerSq rows q n * (4 * b) := by
    calc
      _ = normalizerSq rows q (n + 1) * radiusSq (orbit rows q (n + 1)) := by
        unfold radiusSq
        simp_rw [← normalizerSq_mul_orbit rows hq, ← mul_sum]
      _ = _ := by
        rw [normalizerSq_succ, orbit, radiusSq_beat]
        change _ * (1 + b) ^ 2 * (4 * b / (1 + b) ^ 2) = _
        rw [mul_assoc, mul_div_cancel₀ _ hd.ne']
  rw [hfree, normalizerSq_succ, ← mul_one_add]
  change normalizerSq rows q n * (1 + b) ^ 2 ≤ normalizerSq rows q n * (1 + 4 * b)
  apply mul_le_mul_of_nonneg_left _ (normalizerSq_pos rows hq n).le
  nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb1)]

private theorem log_critical_multiplier (j i : Row) :
    Real.log (4 * attenuation j i) = (3 * (if j = i then 1 else 0) - 1) * Real.log 2 := by
  by_cases h : j = i
  · simp only [attenuation, ite_eq_left h, mul_one]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  · rw [attenuation, ite_eq_right h, ite_eq_right h, show (4 : ℝ) * (1 / 8) = 2⁻¹ by norm_num,
      Real.log_inv]
    ring

private theorem logAmplification_eq (rows : ℕ → Row) (i : Row) (n : ℕ) :
    logAmplification rows i n =
      (3 * (∑ t ∈ range n, if rows t = i then (1 : ℝ) else 0) - n) * Real.log 2 := by
  unfold logAmplification
  simp_rw [log_critical_multiplier]
  rw [← sum_mul, sum_sub_distrib, ← mul_sum]
  simp

private theorem logAmplification_le (rows : ℕ → Row) (i : Row) (n : ℕ) :
    logAmplification rows i n ≤ (n : ℝ) * (2 * Real.log 2) := by
  rw [logAmplification_eq]
  have hc : (∑ t ∈ range n, if rows t = i then (1 : ℝ) else 0) ≤ n := by
    calc
      _ ≤ ∑ _t ∈ range n, (1 : ℝ) := sum_le_sum fun t _ => by split <;> norm_num
      _ = _ := by simp
  have hl : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  calc
    _ ≤ (3 * (n : ℝ) - n) * Real.log 2 := by gcongr
    _ = _ := by ring

private theorem logAmplification_div_tendsto (rows : ℕ → Row) (i : Row)
    (hfreq : Tendsto
      (fun n : ℕ => (∑ t ∈ range n, if rows t = i then (1 : ℝ) else 0) / n)
      atTop (𝓝 (1 / 3))) :
    Tendsto (fun n : ℕ => logAmplification rows i n / n) atTop (𝓝 0) := by
  have h := (((hfreq.const_mul (3 : ℝ)).sub_const 1).mul_const (Real.log 2))
  have hzero : (3 * (1 / 3 : ℝ) - 1) * Real.log 2 = 0 := by ring
  rw [hzero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [logAmplification_eq]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp

private theorem cumulative_radius_le_log (rows : ℕ → Row) {q : Population} (hq : physical q)
    (n : ℕ) :
    (∑ t ∈ range n, radiusSq (orbit rows q t)) ≤ 8 * Real.log (normalizerSq rows q n) := by
  induction n with
  | zero => simp [normalizerSq]
  | succ n ih =>
    let b := dampedSq (rows n) (orbit rows q n)
    have horbit := (orbit_physical_support rows hq n).1
    obtain ⟨hb0, hlow, hhigh⟩ := dampedSq_bounds (rows n) horbit.1
    change 0 ≤ b at hb0
    have hb1 : b ≤ 1 := hhigh.trans horbit.2
    have hbpos : 0 < 1 + b := by positivity
    have hlog : b / 2 ≤ Real.log (1 + b) := by
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos hbpos)
      rw [show 1 - (1 + b)⁻¹ = b / (1 + b) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) hbpos]
      nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb1)]
    have hstep : radiusSq (orbit rows q n) ≤ 8 * (2 * Real.log (1 + b)) := by
      change radiusSq (orbit rows q n) / 8 ≤ b at hlow
      linarith
    rw [sum_range_succ, normalizerSq_succ,
      Real.log_mul (normalizerSq_pos rows hq n).ne' (pow_ne_zero _ hbpos.ne'), Real.log_pow]
    change _ ≤ 8 * (Real.log (normalizerSq rows q n) + (2 : ℕ) * Real.log (1 + b))
    push_cast
    linarith

private theorem normalizerSq_exp_bound (rows : ℕ → Row) {q : Population} (hq : physical q)
    (hlog : ∀ i, Tendsto (fun n : ℕ => logAmplification rows i n / n) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ n : ℕ, normalizerSq rows q n ≤ (n + 1) * Real.exp (C + δ * n) := by
  have htail : ∀ᶠ n : ℕ in atTop, ∀ i, logAmplification rows i n / n < δ :=
    eventually_all.mpr fun i => (tendsto_order.mp (hlog i)).2 δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let C : ℝ := (N + 1 : ℕ) * (2 * Real.log 2)
  have hC : 0 ≤ C := by
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have hcoord (n : ℕ) (i : Row) : logAmplification rows i n ≤ C + δ * n := by
    by_cases hn : N + 1 ≤ n
    · have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hn)
      have h := (div_lt_iff₀ hn0).mp (hN n (by omega) i)
      linarith
    · have hn' : (n : ℝ) ≤ ((N + 1 : ℕ) : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_lt (Nat.lt_of_not_ge hn))
      calc
        _ ≤ (n : ℝ) * (2 * Real.log 2) := logAmplification_le rows i n
        _ ≤ C := mul_le_mul_of_nonneg_right hn'
          (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
        _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hδ.le (Nat.cast_nonneg _))
  have hfree (n : ℕ) : radiusSq (freePopulation rows q n) ≤ Real.exp (C + δ * n) := by
    calc
      _ ≤ ∑ i, q i * Real.exp (C + δ * n) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hcoord n i)) (hq.1 i)
      _ = radiusSq q * Real.exp (C + δ * n) := by rw [radiusSq, sum_mul]
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hq.2
  refine ⟨C, fun n => ?_⟩
  induction n with
  | zero =>
    simpa [normalizerSq] using Real.one_le_exp hC
  | succ n ih =>
    have hexp : Real.exp (C + δ * n) ≤ Real.exp (C + δ * (n + 1)) :=
      Real.exp_le_exp.mpr (by linarith)
    calc
      _ ≤ normalizerSq rows q n + radiusSq (freePopulation rows q (n + 1)) :=
        normalizerSq_growth_le rows hq n
      _ ≤ (n + 1) * Real.exp (C + δ * n) + Real.exp (C + δ * (n + 1)) := by
        simpa only [Nat.cast_succ] using add_le_add ih (hfree (n + 1))
      _ ≤ (n + 1) * Real.exp (C + δ * (n + 1)) + Real.exp (C + δ * (n + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp (show 0 ≤ (n : ℝ) + 1 by positivity)) le_rfl
      _ = _ := by push_cast; ring

private theorem log_normalizerSq_div_tendsto (rows : ℕ → Row) {q : Population} (hq : physical q)
    (hlog : ∀ i, Tendsto (fun n : ℕ => logAmplification rows i n / n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log (normalizerSq rows q n) / n) atTop (𝓝 0) := by
  have hsum (n : ℕ) : 0 ≤ ∑ t ∈ range n, radiusSq (orbit rows q t) :=
    sum_nonneg fun t _ => sum_nonneg fun i _ => (orbit_physical_support rows hq t).1.1 i
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ?_, fun ε hε => ?_⟩
  · have hlog0 : 0 ≤ Real.log (normalizerSq rows q n) := by
      linarith [hsum n, cumulative_radius_le_log rows hq n]
    exact ha.trans_le (div_nonneg hlog0 (Nat.cast_nonneg n))
  obtain ⟨C, hC⟩ := normalizerSq_exp_bound rows hq hlog (show 0 < ε / 2 by positivity)
  have hlogn : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [Function.comp_def] using h
  have hsumLog : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n + C / n) atTop (𝓝 0) := by
    simpa only [zero_add] using (hlogn.add (tendsto_const_div_atTop_nhds_zero_nat C))
  have hsmall := (tendsto_order.mp hsumLog).2 (ε / 2) (by positivity)
  filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have h := Real.log_le_log (normalizerSq_pos rows hq n) (hC n)
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp] at h
  have hle := div_le_div_of_nonneg_right h hnpos.le
  rw [add_div, add_div, mul_div_cancel_right₀ _ hnpos.ne'] at hle
  linarith

/-- Along every deterministic row stream whose three empirical frequencies tend to
`1 / 3`, the squared radius of the actual orbit from a physical initial population has
Cesàro mean tending to zero. The first `n` rows and states are indexed by `t < n`. -/
theorem tendsto_cesaro_radiusSq_of_row_frequencies (rows : ℕ → Row) (q : Population)
    (hq : physical q)
    (hfreq : ∀ i : Row, Tendsto
      (fun n : ℕ => (∑ t ∈ range n, if rows t = i then (1 : ℝ) else 0) / n)
      atTop (𝓝 (1 / 3))) :
    Tendsto (fun n : ℕ => (∑ t ∈ range n, radiusSq (orbit rows q t)) / n) atTop (𝓝 0) := by
  have hlog := log_normalizerSq_div_tendsto rows hq
    (fun i => logAmplification_div_tendsto rows i (hfreq i))
  refine squeeze_zero (g := fun n => 8 * (Real.log (normalizerSq rows q n) / n))
    (fun n => div_nonneg (sum_nonneg fun t _ =>
      sum_nonneg fun i _ => (orbit_physical_support rows hq t).1.1 i) (Nat.cast_nonneg n)) ?_ ?_
  · intro n
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (cumulative_radius_le_log rows hq n) (Nat.cast_nonneg n)
  · simpa using hlog.const_mul (8 : ℝ)

end

end D5.S3.Quantum.AURICOmega.LabelledQubit
