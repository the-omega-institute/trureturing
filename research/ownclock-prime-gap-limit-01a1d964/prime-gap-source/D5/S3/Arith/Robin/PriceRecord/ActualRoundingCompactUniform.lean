import D5.S3.Arith.Robin.PriceRecord.ActualRoundingGapEstimates
import D5.S3.Arith.Robin.ActualRobinClockCovariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A uniform estimate for the literal integer rounding gap on compact
intervals at the square-root scale. -/

noncomputable section

namespace D5.S3.Arith.Robin.PriceRecord.ActualRoundingCompactUniform

open Filter Real
open scoped Topology
open BoundaryPrimePrice ActualRoundingGapEstimates
open D5.S3.Arith.Robin.ActualRobinClockCovariance (g)

lemma clock_price_pos {L : ℝ} (hL : 1 < L) : 0 < g L :=
  div_pos (by norm_num) (mul_pos (zero_lt_one.trans hL) (log_pos hL))

/-- An explicit finite error against the limiting compact profile.
Its open-chamber hypotheses follow eventually on every fixed interval
eps*sqrt L <= p <= M*sqrt L. The exact logarithmic clock is retained. -/
private lemma scaled_gap_chamber_error {L p : ℝ} (hL : 1 < L) (hp : 1 < p)
    (hlo : p ^ (2 : ℕ) < 1 + L * log L)
    (hhi : 1 + L * log L < p ^ (3 : ℕ)) :
    |L * integerGap p (g L) - min (L / p ^ (2 : ℕ)) (1 / 2)| ≤
      L * (((p ^ (2 : ℕ))⁻¹) ^ 2 / (1 - (p ^ (2 : ℕ))⁻¹)) +
        L * ((p ^ (3 : ℕ))⁻¹ / (1 - (p ^ (3 : ℕ))⁻¹)) +
        (1 + log ((1 + L * log L) / p ^ (2 : ℕ)) + |log p - log L / 2|) / log L := by
  have hL0 : 0 < L := by linarith
  have hq : 0 < log L := log_pos hL
  have hlam := clock_price_pos hL
  have hC : cutoff (g L) = 1 + L * log L := by
    simp only [cutoff, g, one_div, inv_inv]
  have hC0 : 0 < 1 + L * log L := by positivity
  have hCr : (1 + L * log L)⁻¹ < 1 :=
    (inv_lt_one₀ hC0).mpr (by nlinarith [mul_pos hL0 hq])
  have hbase := integer_gap_chamber_error hp hlam
    (by simpa only [hC] using hlo) (by simpa only [hC] using hhi)
  rw [hC] at hbase
  let E : ℝ :=
    (1 + L * log L)⁻¹ / (1 - (1 + L * log L)⁻¹) +
      g L * log ((1 + L * log L) / p ^ (2 : ℕ)) +
      ((p ^ (2 : ℕ))⁻¹) ^ 2 / (1 - (p ^ (2 : ℕ))⁻¹) +
      (p ^ (3 : ℕ))⁻¹ / (1 - (p ^ (3 : ℕ))⁻¹)
  have hmin : L * min ((p ^ (2 : ℕ))⁻¹) (g L * log p) =
      min (L / p ^ (2 : ℕ)) (log p / log L) := by
    have hlinear : L * (g L * log p) = log p / log L := by
      dsimp only [g]
      field_simp [hL0.ne', hq.ne']
      <;> ring
    rw [mul_min_of_nonneg _ _ hL0.le, hlinear, div_eq_mul_inv L (p ^ (2 : ℕ))]
  have hscaled : |L * integerGap p (g L) -
      min (L / p ^ (2 : ℕ)) (log p / log L)| ≤ L * E := by
    calc
      _ = |L * (integerGap p (g L) -
          min ((p ^ (2 : ℕ))⁻¹) (g L * log p))| := by
        rw [mul_sub, hmin]
      _ = L * |integerGap p (g L) -
          min ((p ^ (2 : ℕ))⁻¹) (g L * log p)| := by
        rw [abs_mul, abs_of_pos hL0]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbase hL0.le
  have hprofile :
      |min (L / p ^ (2 : ℕ)) (log p / log L) - min (L / p ^ (2 : ℕ)) (1 / 2)| ≤
        |log p - log L / 2| / log L := by
    have hm := abs_min_sub_min_le_max (L / p ^ (2 : ℕ)) (log p / log L)
      (L / p ^ (2 : ℕ)) (1 / 2)
    simp only [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hm
    have heq : log p / log L - 1 / 2 = (log p - log L / 2) / log L := by
      field_simp [hq.ne']
      <;> ring
    rwa [heq, abs_div, abs_of_pos hq] at hm
  have hodds : L * ((1 + L * log L)⁻¹ / (1 - (1 + L * log L)⁻¹)) = 1 / log L := by
    field_simp [hC0.ne', hq.ne', hL0.ne', show 1 - (1 + L * log L)⁻¹ ≠ 0 by linarith]
    <;> ring
  have hlinear : L * (g L * log ((1 + L * log L) / p ^ (2 : ℕ))) =
      log ((1 + L * log L) / p ^ (2 : ℕ)) / log L := by
    dsimp [g]
    field_simp [hL0.ne', hq.ne']
    <;> ring
  calc
    _ ≤ |L * integerGap p (g L) - min (L / p ^ (2 : ℕ)) (log p / log L)| +
        |min (L / p ^ (2 : ℕ)) (log p / log L) - min (L / p ^ (2 : ℕ)) (1 / 2)| :=
      abs_sub_le _ _ _
    _ ≤ L * E + |log p - log L / 2| / log L := add_le_add hscaled hprofile
    _ = _ := by
      dsimp only [E]
      rw [mul_add, mul_add, mul_add, hodds, hlinear]
      ring

/-- The explicit majorant, with the literal cutoff inside its logarithm. -/
def compactError (eps M L : ℝ) : ℝ :=
  2 / (eps ^ (4 : ℕ) * L) + 2 / (eps ^ (3 : ℕ) * sqrt L) +
    (1 + log ((1 + L * log L) / L) +
      3 * max (|log eps|) (|log M|)) / log L

private lemma cutoff_div_clock {L : ℝ} (hL : 0 < L) :
    (1 + L * log L) / L = log L + 1 / L := by
  field_simp [hL.ne']
  <;> ring

private lemma cutoff_div_clock_atTop :
    Tendsto (fun L : ℝ => (1 + L * log L) / L) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  rw [cutoff_div_clock hL]
  exact le_add_of_nonneg_right (div_nonneg (by norm_num) hL.le)

private lemma cutoff_div_clock_sqrt_zero :
    Tendsto (fun L : ℝ => (1 + L * log L) / (L * sqrt L)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun L : ℝ => log L / sqrt L) atTop (𝓝 0) := by
    simpa only [sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have hi : Tendsto (fun L : ℝ => 1 / L) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id
  have hs : Tendsto (fun L : ℝ => 1 / sqrt L) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_sqrt_atTop
  have h := hlog.add (hi.mul hs)
  simp only [mul_zero, add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  have hs0 : sqrt L ≠ 0 := (sqrt_pos.mpr hL).ne'
  field_simp [hL.ne', hs0]
  <;> ring

private lemma eventual_compact_chamber {eps M : ℝ} (heps : 0 < eps) :
    ∀ᶠ L : ℝ in atTop, 1 < L ∧ ∀ p : ℝ,
      eps * sqrt L ≤ p → p ≤ M * sqrt L →
        2 ≤ p ∧ p ^ (2 : ℕ) < 1 + L * log L ∧
          1 + L * log L < p ^ (3 : ℕ) := by
  have heps3 : (0 : ℝ) < eps ^ (3 : ℕ) := pow_pos heps _
  have heps_sqrt := tendsto_sqrt_atTop.const_mul_atTop heps
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    cutoff_div_clock_atTop.eventually_gt_atTop (M ^ (2 : ℕ)),
    cutoff_div_clock_sqrt_zero.eventually_lt_const heps3,
    heps_sqrt.eventually_ge_atTop 2]
    with L hL hClo hChi htwo
  have hL0 : 0 < L := by linarith
  have hs : 0 < sqrt L := sqrt_pos.mpr hL0
  have hs2 : (sqrt L) ^ (2 : ℕ) = L := sq_sqrt hL0.le
  have hs3 : (sqrt L) ^ (3 : ℕ) = L * sqrt L := by
    rw [pow_succ, hs2]
  refine ⟨hL, ?_⟩
  intro p hlo hhi
  have hp0 : 0 ≤ p := (mul_pos heps hs).le.trans hlo
  refine ⟨htwo.trans hlo, ?_, ?_⟩
  · have hp2 : p ^ (2 : ℕ) ≤ M ^ (2 : ℕ) * L := by
      calc
        _ ≤ (M * sqrt L) ^ (2 : ℕ) := pow_le_pow_left₀ hp0 hhi 2
        _ = _ := by rw [mul_pow, hs2]
    exact hp2.trans_lt ((lt_div_iff₀ hL0).mp hClo)
  · have hp3 : eps ^ (3 : ℕ) * (L * sqrt L) ≤ p ^ (3 : ℕ) := by
      calc
        _ = (eps * sqrt L) ^ (3 : ℕ) := by rw [mul_pow, hs3]
        _ ≤ _ := pow_le_pow_left₀ (mul_pos heps hs).le hlo 3
    exact ((div_lt_iff₀ (mul_pos hL0 hs)).mp hChi).trans_le hp3

private lemma finite_compact_majorant {eps M L p : ℝ}
    (heps : 0 < eps) (hL : 1 < L) (hp : 2 ≤ p)
    (hlo : eps * sqrt L ≤ p) (hhi : p ≤ M * sqrt L)
    (hClo : p ^ (2 : ℕ) < 1 + L * log L)
    (hChi : 1 + L * log L < p ^ (3 : ℕ)) :
    |L * integerGap p (g L) - min (L / p ^ (2 : ℕ)) (1 / 2)| ≤
      compactError eps M L := by
  have hL0 : 0 < L := by linarith
  have hs : 0 < sqrt L := sqrt_pos.mpr hL0
  have hq : 0 < log L := log_pos hL
  have hp0 : 0 < p := by linarith
  have hs2 : (sqrt L) ^ (2 : ℕ) = L := sq_sqrt hL0.le
  have hs3 : (sqrt L) ^ (3 : ℕ) = L * sqrt L := by rw [pow_succ, hs2]
  have hs4 : (sqrt L) ^ (4 : ℕ) = L ^ (2 : ℕ) := by
    calc
      _ = ((sqrt L) ^ (2 : ℕ)) ^ (2 : ℕ) := by ring
      _ = _ := by rw [hs2]
  let u : ℝ := (p ^ (2 : ℕ))⁻¹
  let v : ℝ := (p ^ (3 : ℕ))⁻¹
  have hv0 : 0 ≤ v := (inv_pos.mpr (pow_pos hp0 _)).le
  have hu : u ≤ 1 / 2 := by
    have hp2 := (show (2 : ℝ) ≤ (2 : ℝ) ^ (2 : ℕ) by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hp 2)
    simpa only [one_div] using (inv_le_inv₀ (pow_pos hp0 2) (by norm_num)).mpr hp2
  have hv : v ≤ 1 / 2 := by
    have hp3 := (show (2 : ℝ) ≤ (2 : ℝ) ^ (3 : ℕ) by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hp 3)
    simpa only [one_div] using (inv_le_inv₀ (pow_pos hp0 3) (by norm_num)).mpr hp3
  have hdu : 0 < 1 - u := by linarith
  have hdv : 0 < 1 - v := by linarith
  have hdu2 : 1 / (1 - u) ≤ 2 := (div_le_iff₀ hdu).mpr (by linarith)
  have hdv2 : 1 / (1 - v) ≤ 2 := (div_le_iff₀ hdv).mpr (by linarith)
  have hp4 : eps ^ (4 : ℕ) * L ^ (2 : ℕ) ≤ p ^ (4 : ℕ) := by
    calc
      _ = (eps * sqrt L) ^ (4 : ℕ) := by rw [mul_pow, hs4]
      _ ≤ _ := pow_le_pow_left₀ (mul_pos heps hs).le hlo 4
  have hp3 : eps ^ (3 : ℕ) * (L * sqrt L) ≤ p ^ (3 : ℕ) := by
    calc
      _ = (eps * sqrt L) ^ (3 : ℕ) := by rw [mul_pow, hs3]
      _ ≤ _ := pow_le_pow_left₀ (mul_pos heps hs).le hlo 3
  have hfour : L * u ^ (2 : ℕ) ≤ 1 / (eps ^ (4 : ℕ) * L) := by
    calc
      _ = L / p ^ (4 : ℕ) := by
        dsimp [u]
        field_simp [hp0.ne']
        <;> ring
      _ ≤ L / (eps ^ (4 : ℕ) * L ^ (2 : ℕ)) :=
        div_le_div_of_nonneg_left hL0.le (by positivity) hp4
      _ = _ := by
        field_simp [heps.ne', hL0.ne']
        <;> ring
  have hthree : L * v ≤ 1 / (eps ^ (3 : ℕ) * sqrt L) := by
    calc
      _ = L / p ^ (3 : ℕ) := by simp only [v, div_eq_mul_inv]
      _ ≤ L / (eps ^ (3 : ℕ) * (L * sqrt L)) :=
        div_le_div_of_nonneg_left hL0.le (by positivity) hp3
      _ = _ := by
        field_simp [heps.ne', hL0.ne', hs.ne']
        <;> ring
  have hterm2 : L * (u ^ (2 : ℕ) / (1 - u)) ≤ 2 / (eps ^ (4 : ℕ) * L) := by
    calc
      _ = (L * u ^ (2 : ℕ)) * (1 / (1 - u)) := by ring
      _ ≤ (L * u ^ (2 : ℕ)) * 2 :=
        mul_le_mul_of_nonneg_left hdu2 (mul_nonneg hL0.le (sq_nonneg u))
      _ ≤ (1 / (eps ^ (4 : ℕ) * L)) * 2 :=
        mul_le_mul_of_nonneg_right hfour (by norm_num)
      _ = _ := by ring
  have hterm3 : L * (v / (1 - v)) ≤ 2 / (eps ^ (3 : ℕ) * sqrt L) := by
    calc
      _ = (L * v) * (1 / (1 - v)) := by ring
      _ ≤ (L * v) * 2 := mul_le_mul_of_nonneg_left hdv2 (mul_nonneg hL0.le hv0)
      _ ≤ (1 / (eps ^ (3 : ℕ) * sqrt L)) * 2 :=
        mul_le_mul_of_nonneg_right hthree (by norm_num)
      _ = _ := by ring
  let x : ℝ := p / sqrt L
  let B : ℝ := max (|log eps|) (|log M|)
  have hxl : eps ≤ x := (le_div_iff₀ hs).mpr hlo
  have hxu : x ≤ M := (div_le_iff₀ hs).mpr hhi
  have hx0 : 0 < x := heps.trans_le hxl
  have hlogx : log x = log p - log L / 2 := by
    dsimp [x]
    rw [log_div hp0.ne' hs.ne', log_sqrt hL0.le]
  have hxB : |log x| ≤ B := by
    apply abs_le.mpr
    constructor
    · calc
        -B ≤ -|log eps| := neg_le_neg (le_max_left _ _)
        _ ≤ log eps := neg_abs_le _
        _ ≤ log x := log_le_log heps hxl
    · calc
        log x ≤ log M := log_le_log hx0 hxu
        _ ≤ |log M| := le_abs_self _
        _ ≤ B := le_max_right _ _
  have hC0 : 0 < 1 + L * log L := by positivity
  have hlogC : log ((1 + L * log L) / p ^ (2 : ℕ)) =
      log ((1 + L * log L) / L) - 2 * log x := by
    rw [log_div hC0.ne' (pow_pos hp0 2).ne', log_div hC0.ne' hL0.ne',
      log_pow, hlogx]
    norm_num
    <;> ring
  have hnum : 1 + log ((1 + L * log L) / p ^ (2 : ℕ)) +
      |log p - log L / 2| ≤ 1 + log ((1 + L * log L) / L) + 3 * B := by
    rw [hlogC, ← hlogx]
    linarith [(abs_le.mp hxB).1]
  have htermLog := div_le_div_of_nonneg_right hnum hq.le
  have hbase := scaled_gap_chamber_error hL (by linarith : 1 < p) hClo hChi
  exact hbase.trans (by
    change L * (u ^ (2 : ℕ) / (1 - u)) + L * (v / (1 - v)) + _ ≤ _
    exact add_le_add (add_le_add hterm2 hterm3) htermLog)

private lemma log_cutoff_ratio_zero :
    Tendsto (fun L : ℝ => log ((1 + L * log L) / L) / log L) atTop (𝓝 0) := by
  have hi : Tendsto (fun L : ℝ => 1 / log L) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_log_atTop
  have hloglog : Tendsto (fun L : ℝ => log (log L) / log L) atTop (𝓝 0) :=
    isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_log_atTop
  have hupper : Tendsto (fun L : ℝ => (log 2 + log (log L)) / log L)
      atTop (𝓝 0) := by
    have h := (hi.const_mul (log 2)).add hloglog
    simpa only [mul_zero, zero_add, mul_one_div, add_div] using h
  have hb : ∀ᶠ L : ℝ in atTop,
      0 ≤ log ((1 + L * log L) / L) / log L ∧
      log ((1 + L * log L) / L) / log L ≤ (log 2 + log (log L)) / log L := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      tendsto_log_atTop.eventually_ge_atTop 1] with L hL hq
    have hL0 : 0 < L := by linarith
    have hq0 : 0 < log L := by linarith
    have hi0 : 0 ≤ 1 / L := by positivity
    have hi1 : 1 / L ≤ (1 : ℝ) := (div_le_iff₀ hL0).mpr (by linarith)
    have harg : 1 ≤ log L + 1 / L := by linarith
    have harg0 : 0 < log L + 1 / L := by linarith
    have harg2 : log L + 1 / L ≤ 2 * log L := by linarith
    rw [cutoff_div_clock hL0]
    refine ⟨div_nonneg (log_nonneg harg) hq0.le, ?_⟩
    apply div_le_div_of_nonneg_right _ hq0.le
    calc
      log (log L + 1 / L) ≤ log (2 * log L) := log_le_log harg0 harg2
      _ = _ := log_mul (by norm_num) hq0.ne'
  exact squeeze_zero' (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) hupper

/-- The displayed majorant tends to zero by genuine log/sqrt limits. -/
theorem compactError_tendsto_zero {eps M : ℝ} (heps : 0 < eps) :
    Tendsto (compactError eps M) atTop (𝓝 0) := by
  have hfour : Tendsto (fun L : ℝ => 2 / (eps ^ (4 : ℕ) * L)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_id.const_mul_atTop (pow_pos heps 4))
  have hthree : Tendsto (fun L : ℝ => 2 / (eps ^ (3 : ℕ) * sqrt L)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_sqrt_atTop.const_mul_atTop (pow_pos heps 3))
  have hconst : Tendsto (fun L : ℝ =>
      (1 + 3 * max (|log eps|) (|log M|)) / log L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h := (hfour.add hthree).add (hconst.add log_cutoff_ratio_zero)
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [] with L
  dsimp [compactError]
  ring

/-- One threshold works for every real p in the whole rescaled interval. -/
theorem eventual_compact_gap_majorant {eps M : ℝ} (heps : 0 < eps) (_hM : eps < M) :
    ∀ᶠ L : ℝ in atTop, ∀ p : ℝ,
      eps * sqrt L ≤ p → p ≤ M * sqrt L →
      |L * integerGap p (g L) - min (L / p ^ (2 : ℕ)) (1 / 2)| ≤
        compactError eps M L := by
  filter_upwards [eventual_compact_chamber (M := M) heps] with L hL
  intro p hlo hhi
  obtain ⟨hp, hClo, hChi⟩ := hL.2 p hlo hhi
  exact finite_compact_majorant heps hL.1 hp hlo hhi hClo hChi

/-- Uniform convergence of the scaled rounding loss to the compact profile. -/
theorem actual_gap_uniform_on_compact :
    ∀ eps M : ℝ, 0 < eps → eps < M → ∀ eta : ℝ, 0 < eta →
      ∀ᶠ L : ℝ in atTop, ∀ p : ℝ,
        eps * sqrt L ≤ p → p ≤ M * sqrt L →
        |L * integerGap p (g L) - min (L / p ^ (2 : ℕ)) (1 / 2)| < eta := by
  intro eps M heps hM eta heta
  filter_upwards [eventual_compact_gap_majorant heps hM,
    (compactError_tendsto_zero (M := M) heps).eventually_lt_const heta] with L hbound hsmall
  intro p hlo hhi
  exact (hbound p hlo hhi).trans_lt hsmall

end D5.S3.Arith.Robin.PriceRecord.ActualRoundingCompactUniform
