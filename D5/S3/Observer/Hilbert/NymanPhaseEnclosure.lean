/- GID: D5/S3/Observer/Hilbert/NymanPhaseEnclosure
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanPhaseEnclosure
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: The alternating power symbol lies in an explicit asymmetric interval. -/

import D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The diagonal autocorrelation and the signed geometric tail give explicit bounds at π. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Hilbert.NymanPhaseEnclosure

open Set MeasureTheory Filter Real Stirling
open scoped Topology BigOperators Interval
open D5.S3.Observer.Hilbert.NymanPowerPhase D5.S3.Observer.Hilbert.NymanPowerSymbol
open D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure

private noncomputable def diagDensity (t : ℝ) : ℝ := Int.fract t ^ 2 / t ^ 2

private theorem diag_integrable : IntegrableOn diagDensity (Ioi (0 : ℝ)) := by
  have hfun : density 1 = diagDensity := by
    funext t
    simp only [diagDensity, density, pow_two, Nat.cast_one, inv_one, one_mul]
  exact hfun ▸ density_integrable 1

private theorem fract_on_cell (j : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (j : ℝ) ((j : ℝ) + 1)) : Int.fract t = t - j := by
  conv_lhs =>
    rw [show t = (j : ℝ) + (t - (j : ℝ)) by ring, Int.fract_natCast_add,
      Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩]

private theorem diag_balance_cell (j : ℕ) :
    (∫ t in (j : ℝ)..((j : ℝ)+1), 2 * (Int.fract t / t) - diagDensity t) =
      1 / ((j : ℝ) + 1) := by
  have hj : (j : ℝ) ≤ (j : ℝ) + 1 := by linarith
  have heq :
      (∫ t in (j : ℝ)..((j : ℝ)+1), 2 * (Int.fract t / t) - diagDensity t) =
        ∫ t in (j : ℝ)..((j : ℝ)+1), 1 - (j : ℝ)^2 * t^(-2 : ℤ) := by
    apply intervalIntegral.integral_congr_Ioo_of_le hj
    intro t ht
    have ht0 : 0 < t := (Nat.cast_nonneg j).trans_lt ht.1
    change 2 * (Int.fract t / t) - Int.fract t ^ 2 / t ^ 2 = 1 - (j : ℝ)^2 * t^(-2 : ℤ)
    rw [fract_on_cell j ht]
    simp only [zpow_neg, zpow_ofNat]
    field_simp
    ring
  rw [heq]
  by_cases h : j = 0
  · simp [h, intervalIntegral.integral_const]
  have hjpos : (0 : ℝ) < j := by exact_mod_cast Nat.pos_of_ne_zero h
  have hz : (0 : ℝ) ∉ uIcc (j : ℝ) ((j : ℝ)+1) := by
    rw [uIcc_of_le hj]
    exact fun hz => (not_le_of_gt hjpos) hz.1
  have hi : IntervalIntegrable (fun t : ℝ => t ^ (-2 : ℤ)) volume
      (j : ℝ) ((j : ℝ) + 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hj).mpr
    have hc : ContinuousOn (fun t : ℝ => t ^ (-2 : ℤ)) (Icc (j : ℝ) ((j : ℝ) + 1)) :=
      continuousOn_id.zpow₀ _ fun t ht => Or.inl (hjpos.trans_le ht.1).ne'
    exact (hc.intervalIntegrable_of_Icc hj).1
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hi.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    integral_zpow (n := -2) (Or.inr ⟨by norm_num, hz⟩)]
  simp only [smul_eq_mul]
  norm_num
  field_simp [hjpos.ne', show (j : ℝ) + 1 ≠ 0 by positivity]
  ring

private theorem diag_cell_integrable (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable diagDensity volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
    (diag_integrable.mono_set fun _ ht => ha.trans_lt ht.1)

private theorem diag_balance_prefix (n : ℕ) :
    2 * (∫ t in (0 : ℝ)..(n : ℝ), Int.fract t / t) -
      (∫ t in (0 : ℝ)..(n : ℝ), diagDensity t) = (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonic_zero]
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hstep : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    have hi := integrable_fract_div n (n + 1) hn hstep
    have hd := diag_cell_integrable n (n + 1) hn hstep
    have he := diag_balance_cell n
    rw [intervalIntegral.integral_sub (hi.const_mul _) hd, intervalIntegral.integral_const_mul] at he
    rw [Nat.cast_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals
        (integrable_fract_div 0 n le_rfl hn) hi,
      ← intervalIntegral.integral_add_adjacent_intervals
        (diag_cell_integrable 0 n le_rfl hn) hd]
    simp only [one_div] at he
    linarith only [ih, he]

private theorem autocorrelation_diagonal :
    autocorrelation 1 = log (2 * π) - eulerMascheroniConstant := by
  let F := fun n : ℕ => ∫ t in (0 : ℝ)..(n : ℝ), diagDensity t
  have hA := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) diag_integrable tendsto_natCast_atTop_atTop
  have hlog := (continuousAt_log (show √π ≠ 0 by positivity)).tendsto.comp tendsto_stirlingSeq_sqrt_pi
  have hH := tendsto_harmonic_sub_log
  have hlimit := ((hlog.const_mul 2).add (tendsto_const_nhds (x := log 2))).sub hH
  have heq : ∀ᶠ n : ℕ in atTop,
      2 * log (stirlingSeq n) + log 2 - ((harmonic n : ℝ) - log (n : ℝ)) = F n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hb := diag_balance_prefix n
    rw [integral_fract_div_log_factorial n hn] at hb
    dsimp [F]
    rw [log_stirlingSeq_formula, log_div hp.ne' (by positivity), log_exp,
      log_mul (by norm_num : (2 : ℝ) ≠ 0) hp.ne']
    linarith only [hb]
  have hm := tendsto_nhds_unique hA (hlimit.congr' heq)
  rw [log_sqrt pi_nonneg] at hm
  rw [log_mul (by norm_num : (2 : ℝ) ≠ 0) pi_pos.ne']
  have hdef : (∫ t in Ioi (0 : ℝ), diagDensity t) = autocorrelation 1 := by
    simp [autocorrelation, diagDensity, pow_two]
  rw [hdef] at hm
  linarith only [hm]

private theorem alternating_error_enclosure {s c : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (d : ℕ → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hd : ∀ n, d n ≤ c * s ^ (n + 1)) :
    -(c * s / (1 - s ^ 2)) ≤ (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * d n) ∧
      (∑' n : ℕ, (-1 : ℝ) ^ (n + 1) * d n) ≤ c * s ^ 2 / (1 - s ^ 2) := by
  let e := fun n : ℕ => (-1 : ℝ) ^ (n + 1) * d n
  have hs2 : s ^ 2 < 1 := by nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1.le)]
  have hg := hasSum_geometric_of_lt_one (sq_nonneg s) hs2
  have hlow : HasSum (fun n : ℕ => c * s * (s ^ 2) ^ n) (c * s / (1 - s ^ 2)) := by
    simpa only [div_eq_mul_inv] using hg.mul_left (c * s)
  have hupp : HasSum (fun n : ℕ => c * s ^ 2 * (s ^ 2) ^ n) (c * s ^ 2 / (1 - s ^ 2)) := by
    simpa only [div_eq_mul_inv] using hg.mul_left (c * s ^ 2)
  have hall : Summable (fun n : ℕ => c * s ^ (n + 1)) := by
    simpa only [pow_succ, mul_assoc, mul_left_comm, mul_comm] using
      (hasSum_geometric_of_lt_one hs0 hs1).summable.mul_left (c * s)
  have he : Summable e := by
    apply hall.of_norm_bounded
    intro n
    simpa [e, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hd0 n)] using hd n
  have hev : Summable (fun n : ℕ => e (2 * n)) :=
    he.comp_injective (fun _ _ h => by omega)
  have hod : Summable (fun n : ℕ => e (2 * n + 1)) :=
    he.comp_injective (fun _ _ h => by omega)
  have hsignedEven (n : ℕ) : e (2 * n) = -d (2 * n) := by
    simp [e, pow_succ, pow_mul]
  have hsignedOdd (n : ℕ) : e (2 * n + 1) = d (2 * n + 1) := by
    simp [e, pow_succ, pow_mul]
  have hpos (n : ℕ) : 0 ≤ e (2 * n + 1) := by rw [hsignedOdd]; exact hd0 _
  have hneg (n : ℕ) : e (2 * n) ≤ 0 := by rw [hsignedEven]; exact neg_nonpos.mpr (hd0 _)
  have hlo (n : ℕ) : -(c * s * (s ^ 2) ^ n) ≤ e (2 * n) := by
    rw [hsignedEven, neg_le_neg_iff]
    have hp : s ^ (2 * n + 1) = s * (s ^ 2) ^ n := by
      rw [pow_succ, pow_mul]
      ring
    simpa only [hp, mul_assoc] using hd (2 * n)
  have hhi (n : ℕ) : e (2 * n + 1) ≤ c * s ^ 2 * (s ^ 2) ^ n := by
    rw [hsignedOdd]
    have hp : s ^ (2 * n + 1 + 1) = s ^ 2 * (s ^ 2) ^ n := by
      rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, pow_add, pow_mul]
      ring
    simpa only [hp, mul_assoc] using hd (2 * n + 1)
  have hb := Summable.tsum_le_tsum hlo hlow.neg.summable hev
  have ht := Summable.tsum_le_tsum hhi hod hupp.summable
  have hp' : 0 ≤ ∑' n : ℕ, e (2 * n + 1) := tsum_nonneg hpos
  have hn' : (∑' n : ℕ, e (2 * n)) ≤ 0 := tsum_nonpos hneg
  rw [hlow.neg.tsum_eq] at hb
  rw [hupp.tsum_eq] at ht
  change _ ≤ (∑' n, e n) ∧ (∑' n, e n) ≤ _
  rw [← tsum_even_add_odd hev hod]
  constructor <;> linarith only [hb, ht, hp', hn']

/-- The value at the alternating phase has a closed main term with separate odd and even
error bounds. -/
theorem symbol_pi_closed_enclosure (p : ℕ) (hp : 2 ≤ p) :
    let r : ℝ := (Real.sqrt (p : ℝ))⁻¹
    let B := Real.log (2 * Real.pi) - Real.eulerMascheroniConstant
    let M := (B - r) / (1 + r) - r * Real.log p / (1 + r) ^ 2
    symbol p Real.pi ∈ Set.Icc
      (M - 5 * r ^ 3 / (12 * (1 - r ^ 6)))
      (M + 5 * r ^ 6 / (12 * (1 - r ^ 6))) := by
  let r : ℝ := (Real.sqrt (p : ℝ))⁻¹
  let B := Real.log (2 * Real.pi) - Real.eulerMascheroniConstant
  let x := -r
  let M := (B - r) / (1 + r) - r * Real.log p / (1 + r) ^ 2
  have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hpR
  have hroot : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  have hr0 : 0 ≤ r := inv_nonneg.mpr hroot.le
  have hr1 : r < 1 := by
    apply inv_lt_one_of_one_lt₀
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one hpR
  have hx : ‖x‖ < 1 := by
    simpa only [x, norm_neg, Real.norm_eq_abs, abs_of_nonneg hr0] using hr1
  have hs0 : 0 ≤ r ^ 3 := pow_nonneg hr0 _
  have hs1 : r ^ 3 < 1 := pow_lt_one₀ hr0 hr1 (by decide)
  have hr2 : r ^ 2 = (p : ℝ)⁻¹ := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hp0.le]
  have hscale (k : ℕ) : r ^ k * ((p : ℝ) ^ k) = Real.sqrt ((p : ℝ) ^ k) := by
    have hR : r * (p : ℝ) = Real.sqrt (p : ℝ) := by
      calc
        r * (p : ℝ) = r * (Real.sqrt (p : ℝ)) ^ 2 := by rw [Real.sq_sqrt hp0.le]
        _ = _ := by
          dsimp only [r]
          field_simp [hroot.ne']
    rw [← mul_pow, hR]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul_natCast hp0.le, ← Real.rpow_natCast_mul hp0.le, mul_comm]
  let g := fun k : ℕ => x ^ k * (1 + B + (k : ℝ) * Real.log p)
  let d := fun n : ℕ => 2 * powerCoeff p (n + 1) -
    r ^ (n + 1) * (1 + B + ((n + 1 : ℕ) : ℝ) * Real.log p)
  have hdb (n : ℕ) : 0 ≤ d n ∧ d n ≤ (5 / 12 : ℝ) * (r ^ 3) ^ (n + 1) := by
    let k := n + 1
    have hq : 1 ≤ p ^ k := one_le_pow₀ (by omega : 1 ≤ p)
    have h := autocorrelation_integer_enclosure (p ^ k) hq
    have h' := Set.mem_Icc.mp h
    rw [Nat.cast_pow, Real.log_pow] at h'
    change 0 ≤ 2 * powerCoeff p k -
        r ^ k * (1 + B + (k : ℝ) * Real.log p) ∧
      2 * powerCoeff p k - r ^ k * (1 + B + (k : ℝ) * Real.log p) ≤
        (5 / 12 : ℝ) * (r ^ 3) ^ k
    have hexpr : 2 * powerCoeff p k - r ^ k * (1 + B + (k : ℝ) * Real.log p) =
      (2 * r ^ k) * ((p : ℝ) ^ k * autocorrelation (((p : ℝ) ^ k)⁻¹) -
        (1 - Real.eulerMascheroniConstant + Real.log (2 * Real.pi) + (k : ℝ) * Real.log p) / 2) := by
      unfold powerCoeff
      rw [← hscale]
      dsimp only [B]
      ring
    have hupper : (2 * r ^ k) * (5 / (24 * ((p : ℝ) ^ k))) =
        (5 / 12 : ℝ) * (r ^ 3) ^ k := by
      rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← hr2]
      have hpows : r ^ k * (r ^ 2) ^ k = (r ^ 3) ^ k := by
        rw [← mul_pow, ← pow_succ']
      rw [← hpows]
      ring
    rw [hexpr]
    refine ⟨mul_nonneg (by positivity) h'.1, ?_⟩
    rw [← hupper]
    exact mul_le_mul_of_nonneg_left h'.2 (by positivity)
  have hbound := alternating_error_enclosure hs0 hs1 d
    (fun n => (hdb n).1) (fun n => (hdb n).2)
  let e := fun n : ℕ => (-1 : ℝ) ^ (n + 1) * d n
  change -( (5 / 12 : ℝ) * (r ^ 3) / (1 - (r ^ 3)^2)) ≤ (∑' n, e n) ∧
    (∑' n, e n) ≤ (5 / 12 : ℝ) * (r ^ 3)^2 / (1 - (r ^ 3)^2) at hbound
  have he : Summable e := by
    apply ((summable_geometric_of_lt_one hs0 hs1).mul_left ((5 / 12 : ℝ) * r ^ 3)).of_norm_bounded
    intro n
    simpa [e, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (hdb n).1, pow_succ,
      mul_assoc, mul_left_comm, mul_comm] using (hdb n).2
  have hg : HasSum g ((1 + B) * (1 - x)⁻¹ + Real.log p * (x / (1 - x)^2)) := by
    refine (((hasSum_geometric_of_norm_lt_one hx).mul_left (1 + B)).add
      ((hasSum_coe_mul_geometric_of_norm_lt_one hx).mul_left (Real.log p))).congr_fun ?_
    intro k
    dsimp only [g]
    ring
  have htail : Summable (fun n => g (n + 1)) :=
    hg.summable.comp_injective (fun _ _ h => by omega)
  have hseries : B + (∑' n, g (n + 1)) = M := by
    have hzero := hg.summable.tsum_eq_zero_add
    rw [hg.tsum_eq] at hzero
    have hmain : (1 + B) * (1 - x)⁻¹ + Real.log p * (x / (1 - x)^2) - g 0 + B = M := by
      dsimp [g, x, M]
      rw [show 1 - -r = 1 + r by ring]
      field_simp [show 1 + r ≠ 0 by positivity]
      ring
    linarith only [hzero, hmain]
  have hsymbol : symbol p Real.pi = M + (∑' n, e n) := by
    unfold symbol
    have hzero : powerCoeff p 0 = B := by
      simpa only [powerCoeff, pow_zero, Real.sqrt_one, inv_one, one_mul, B] using autocorrelation_diagonal
    rw [hzero, ← tsum_mul_left, ← hseries, add_assoc, ← htail.tsum_add he]
    congr 1
    apply tsum_congr
    intro n
    rw [Real.cos_nat_mul_pi]
    dsimp only [g, d, e, x]
    rw [neg_pow]
    ring
  dsimp only
  change M - 5 * r ^ 3 / (12 * (1 - r ^ 6)) ≤ symbol p Real.pi ∧
    symbol p Real.pi ≤ M + 5 * r ^ 6 / (12 * (1 - r ^ 6))
  rw [hsymbol]
  have hp6 : (r ^ 3) ^ 2 = r ^ 6 := by ring
  rw [hp6] at hbound
  rcases hbound with ⟨hl, hu⟩
  have hnorm (y : ℝ) : 5 * y / (12 * (1 - r ^ 6)) =
      (5 / 12 : ℝ) * y / (1 - r ^ 6) := by
    rw [div_mul_eq_div_div]
    ring
  rw [hnorm, hnorm]
  constructor <;> linarith only [hl, hu]

#print axioms symbol_pi_closed_enclosure

private theorem geometric_cosine_moments {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (T L θ : ℝ) :
    let t := Real.cos θ
    let D := 1 + r^2 - 2*r*t
    HasSum (fun k : ℕ => r^k * (T + (k : ℝ)*L) * Real.cos ((k : ℝ)*θ))
      (T * ((1-r*t)/D) + L * (r*((1+r^2)*t-2*r)/D^2)) := by
  let z : ℂ := (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let t := Real.cos θ
  let u := Real.sin θ
  let D := 1 + r^2 - 2*r*t
  have hz : ‖z‖ < 1 := by
    simpa [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀,
      Complex.exp_ofReal_mul_I, Complex.norm_cos_add_sin_mul_I] using hr₁
  have hzr : z.re = r*t := by
    simp [z, t, Complex.exp_ofReal_mul_I_re, Complex.mul_re]
  have hzi : z.im = r*u := by
    simp [z, u, Complex.exp_ofReal_mul_I_im, Complex.mul_im]
  have hcircle : t^2 + u^2 = 1 := by
    dsimp [t, u]
    linarith only [Real.sin_sq_add_cos_sq θ]
  have hD : 0 < D := by
    dsimp [D, t]
    nlinarith [mul_nonneg hr₀ (sub_nonneg.mpr (Real.cos_le_one θ)), sq_pos_of_ne_zero (sub_ne_zero.mpr hr₁.ne')]
  have hnorm : Complex.normSq (1-z) = D := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, hzr, hzi]
    dsimp [D]
    linear_combination r^2 * hcircle
  have halg₀ : ((1-z)⁻¹).re = (1-r*t)/D := by
    simp only [← one_div, Complex.div_re, Complex.one_re, Complex.one_im, Complex.sub_re,
      hzr, hnorm]
    ring
  have hnorm₂ : Complex.normSq ((1-z)^2) = D^2 := by rw [pow_two, Complex.normSq_mul, hnorm, pow_two]
  have halg₁ : (z / (1-z)^2).re = r*((1+r^2)*t-2*r)/D^2 := by
    rw [Complex.div_re, hnorm₂, pow_two (1-z)]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, hzr, hzi]
    field_simp [hD.ne']
    linear_combination (r^3*t-2*r^2) * hcircle
  have hpow (k : ℕ) : (z^k).re = r^k * Real.cos ((k : ℝ)*θ) := by
    have hexp : (Complex.exp ((θ : ℂ) * Complex.I))^k =
        Complex.exp ((((k : ℝ)*θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul]
      push_cast
      rw [mul_assoc]
    dsimp only [z]
    rw [mul_pow, hexp, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.exp_ofReal_mul_I_re]
  have hs := ((hasSum_geometric_of_norm_lt_one hz).mul_left (T : ℂ)).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hz).mul_left (L : ℂ))
  have hs' := Complex.hasSum_re hs
  dsimp only
  convert hs' using 1
  · ext k
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, hpow]
    ring
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, halg₀, halg₁]
    rfl

private theorem log_reciprocal_bound {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    -2 * Real.log r ≤ r⁻¹ - r := by
  let f (x : ℝ) := x⁻¹ - x + 2 * Real.log x
  let f' (x : ℝ) := -(x⁻¹)^2 - 1 + 2/x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (f' x) x := by
    convert (((hasDerivAt_id' x).inv hx.ne').fun_sub (hasDerivAt_id' x)).fun_add
      ((Real.hasDerivAt_log hx.ne').const_mul 2) using 1
    dsimp [f']
    ring
  have hc : ContinuousOn f (Ioi 0) := fun x hx =>
    (hd x hx).continuousAt.continuousWithinAt
  have hAnti : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _) hc
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      dsimp [f']
      rw [div_eq_mul_inv]
      nlinarith only [sq_nonneg (x⁻¹ - 1)]
  have h := hAnti (show r ∈ Ioi 0 from hr) (show (1 : ℝ) ∈ Ioi 0 from (zero_lt_one : (0 : ℝ) < 1)) hr'
  dsimp only [f] at h
  norm_num at h
  linarith

private theorem cosine_moment_gap {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {T L : ℝ} (hT : 2 ≤ T) (hL : 0 ≤ L) (hL' : L ≤ r⁻¹-r) (θ : ℝ) :
    let t := Real.cos θ
    let D := 1 + r^2 - 2*r*t
    let H := r*(1-r)/((1+r)*D)
    let F := fun x : ℝ => T*((1-r*x)/(1+r^2-2*r*x)) +
      L*(r*((1+r^2)*x-2*r)/(1+r^2-2*r*x)^2)
    0 ≤ F t - F (-1) := by
  dsimp only
  let t := Real.cos θ
  let D := 1 + r^2 - 2*r*t
  let H := r*(1-r)/((1+r)*D)
  let K := (1-4*r+r^2)/(1-r^2)
  have hD : 0 < D := by
    dsimp [D, t]
    nlinarith [mul_nonneg hr.le (sub_nonneg.mpr (Real.cos_le_one θ)),
      sq_pos_of_ne_zero (sub_ne_zero.mpr hr'.ne')]
  have hrD : 0 < 1-r^2 := by
    nlinarith [mul_pos (sub_pos.mpr hr') (show 0 < 1+r by positivity)]
  have ht : 0 ≤ 1+t := by dsimp [t]; linarith [Real.neg_one_le_cos θ]
  have hdel : T*((1-r*t)/D) + L*(r*((1+r^2)*t-2*r)/D^2) -
      (T*(1/(1+r)) + L*(-r/(1+r)^2)) =
      (1+t)*H*(T + L*(K + 2*r*(1-r)*(1+t)/((1+r)*D))) := by
    dsimp only [H, K]
    generalize hd : D = d
    have hd₀ : d ≠ 0 := by rw [← hd]; exact hD.ne'
    field_simp [hd₀, hrD.ne', show 1+r ≠ 0 by positivity]
    rw [← hd]
    dsimp [D]
    ring
  have hbase : 0 ≤ T + L*K := by
    by_cases hk : 0 ≤ K
    · linarith [mul_nonneg hL hk]
    · have hlower := mul_le_mul_of_nonpos_right hL' (le_of_not_ge hk)
      have hrK : (r⁻¹-r)*K = r+r⁻¹-4 := by
        dsimp [K]
        field_simp [hr.ne', hrD.ne']
        ring
      have hridge : 2 ≤ r+r⁻¹ := by
        have hh : (2 : ℝ) - r ≤ 1 / r := by
          apply (le_div_iff₀ hr).mpr
          nlinarith only [sq_nonneg (r-1)]
        simpa [one_div] using (sub_le_iff_le_add'.mp hh)
      rw [hrK] at hlower
      nlinarith only [hlower, hridge, hT]
  have hplus : 0 ≤ 2*r*(1-r)*(1+t)/((1+r)*D) :=
    div_nonneg (mul_nonneg (by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hr'.le)]) ht)
      (by positivity)
  have hH : 0 ≤ H := div_nonneg (mul_nonneg hr.le (sub_nonneg.mpr hr'.le)) (by positivity)
  have hd₀ : (1-r*(-1 : ℝ))/(1+r^2-2*r*(-1 : ℝ)) = 1/(1+r) := by
    rw [show 1+r^2-2*r*(-1 : ℝ) = (1+r)^2 by ring]
    field_simp [show 1+r ≠ 0 by positivity]
    ring
  have hd₁ : r*((1+r^2)*(-1 : ℝ)-2*r)/(1+r^2-2*r*(-1 : ℝ))^2 = -r/(1+r)^2 := by
    rw [show 1+r^2-2*r*(-1 : ℝ) = (1+r)^2 by ring]
    field_simp [show 1+r ≠ 0 by positivity]
    ring
  rw [hd₀, hd₁]
  change 0 ≤ T*((1-r*t)/D) + L*(r*((1+r^2)*t-2*r)/D^2) -
    (T*(1/(1+r)) + L*(-r/(1+r)^2))
  rw [hdel]
  exact mul_nonneg (mul_nonneg ht hH) (by nlinarith only [hbase, mul_nonneg hL hplus])

private theorem geometric_correction_gap {r : ℝ} (hr : 0 ≤ r) (hr₃ : r^3 ≤ 3/8) (θ : ℝ) :
    let s := r^3
    let t := Real.cos θ
    let C := π^2/36
    let D := 1+s^2-2*s*t
    (1+t)*r^3/20 ≤ C*((1-s*t)/D) - C*((1-s*(-1))/(1+s^2-2*s*(-1))) := by
  dsimp only
  let s := r^3
  let t := Real.cos θ
  let C := π^2/36
  let D := 1+s^2-2*s*t
  have hs : 0 ≤ s := pow_nonneg hr _
  have ht₀ : -1 ≤ t := Real.neg_one_le_cos θ
  have ht₁ : t ≤ 1 := Real.cos_le_one θ
  have ht : 0 ≤ 1+t := by linarith
  have hs' : s ≤ 3/8 := hr₃
  have hd : 0 < D := by
    dsimp [D]
    nlinarith [mul_nonneg hs (sub_nonneg.mpr ht₁), sq_nonneg (s-3/8)]
  have hD : D ≤ (1+s)^2 := by
    dsimp [D]
    nlinarith [mul_nonneg hs ht]
  have hC : 1/4 ≤ C := by
    dsimp [C]
    nlinarith [Real.pi_gt_three, sq_nonneg (π-3)]
  have hdiff : C*((1-s*t)/D) - C*((1-s*(-1))/(1+s^2-2*s*(-1))) =
      ((1+t)*s)*(C*(1-s)/((1+s)*D)) := by
    rw [show 1+s^2-2*s*(-1 : ℝ) = (1+s)^2 by ring]
    generalize hD' : D = d
    have hd' : d ≠ 0 := by rw [← hD']; exact hd.ne'
    field_simp [hd', show 1+s ≠ 0 by positivity]
    rw [← hD']
    dsimp [D]
    ring
  have hlow : 1/20 ≤ C*(1-s)/((1+s)*D) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hprod : (1+s)*D ≤ (11/8 : ℝ)^3 := by
      calc
        _ ≤ (1+s)*(1+s)^2 := mul_le_mul_of_nonneg_left hD (by positivity)
        _ = (1+s)^3 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) 3
    have hnum : (1/4 : ℝ)*(5/8) ≤ C*(1-s) :=
      mul_le_mul hC (by linarith) (by norm_num) (by linarith)
    linarith only [hnum, hprod]
  change (1+t)*s/20 ≤ _
  rw [hdiff]
  simpa only [div_eq_mul_inv, one_mul] using
    mul_le_mul_of_nonneg_left hlow (mul_nonneg ht hs)

private theorem cosine_deficit_bound {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hr₂ : r^2 ≤ 1/2) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 ≤ δ n ∧ δ n ≤ r^(5*(n+1))/16) (x : ℝ) :
    let e := fun n : ℕ => δ n *
      (Real.cos (((n+1 : ℕ) : ℝ)*(x+π)) - Real.cos (((n+1 : ℕ) : ℝ)*π))
    Summable e ∧ (∑' n, e n) ≤ (1-Real.cos x)*r^3/23 := by
  let e (n : ℕ) := δ n *
    (Real.cos (((n+1 : ℕ) : ℝ)*(x+π)) - Real.cos (((n+1 : ℕ) : ℝ)*π))
  let a := 1-Real.cos x
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.cos_le_one x)
  have hgeom : Summable (fun n : ℕ => r^(5*(n+1))/8) := by
    have ht : r^5 < 1 := pow_lt_one₀ hr₀ hr₁ (by decide)
    have h := ((summable_geometric_of_lt_one (pow_nonneg hr₀ 5) ht).mul_left (r^5)).div_const 8
    refine h.congr ?_
    intro n
    calc
      _ = (r^5)^(n+1)/8 := by rw [pow_succ' (r^5) n]
      _ = _ := by rw [← pow_mul]
  have he : Summable e := by
    apply hgeom.of_norm_bounded
    intro n
    dsimp only [e]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hδ n).1]
    have h := (abs_sub _ _).trans (add_le_add
      (Real.abs_cos_le_one (((n+1 : ℕ) : ℝ)*(x+π)))
      (Real.abs_cos_le_one (((n+1 : ℕ) : ℝ)*π)))
    nlinarith only [mul_le_mul_of_nonneg_left h (hδ n).1, (hδ n).2]
  have hEven : Summable (fun n : ℕ => e (2*n)) := he.comp_injective (by
    intro i j h
    change 2*i = 2*j at h
    omega)
  have hOdd : Summable (fun n : ℕ => e (2*n+1)) := he.comp_injective (by
    intro i j h
    change 2*i+1 = 2*j+1 at h
    omega)
  have heq (n : ℕ) : e n = δ n*((-1 : ℝ)^(n+1)*
      (Real.cos (((n+1 : ℕ) : ℝ)*x)-1)) := by
    dsimp only [e]
    rw [mul_add, Real.cos_add_nat_mul_pi, Real.cos_nat_mul_pi]
    ring
  have hod (j : ℕ) : e (2*j+1) ≤ 0 := by
    rw [heq, show 2*j+1+1 = 2*(j+1) by omega, pow_mul]
    norm_num
    exact mul_nonpos_of_nonneg_of_nonpos (hδ _).1 (sub_nonpos.mpr (Real.cos_le_one _))
  have h9 (j : ℕ) : (2*(j : ℝ)+1)^2 ≤ 9^j := by
    have h : (2*(j : ℝ)+1) ≤ 3^j := by
      induction j with
      | zero => norm_num
      | succ n ih =>
        push_cast
        rw [pow_succ]
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ (3^j : ℝ)^2 := pow_le_pow_left₀ (by positivity) h 2
      _ = (3^2 : ℝ)^j := by rw [← pow_mul, ← pow_mul, Nat.mul_comm j 2]
      _ = _ := by norm_num
  have h10 : r^10 ≤ 1/32 := by
    have h := pow_le_pow_left₀ (pow_nonneg hr₀ 2) hr₂ 5
    norm_num [← pow_mul] at h
    exact h
  let major (j : ℕ) := (a*r^5/16)*(9*r^10)^j
  have ht : 9*r^10 < 1 := by linarith
  have hsumMajor := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 9*r^10) ht).mul_left
    (a*r^5/16)
  have hE (j : ℕ) : e (2*j) ≤ major j := by
    have he' : e (2*j) = δ (2*j)*(1-Real.cos (((2*j+1 : ℕ) : ℝ)*x)) := by
      rw [heq, pow_succ, pow_mul]
      norm_num
    rw [he']
    have hcos := one_sub_cos_nat_mul_le (2*j+1) x
    calc
      _ ≤ δ (2*j) * (((2*j+1 : ℕ) : ℝ)^2*a) :=
        mul_le_mul_of_nonneg_left hcos (hδ _).1
      _ ≤ (r^(5*(2*j+1))/16) * (9^j*a) := by
        apply mul_le_mul (hδ _).2 _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right (by push_cast; exact h9 j) ha
      _ = major j := by
        rw [show 5*(2*j+1) = 5+10*j by omega, pow_add, pow_mul]
        dsimp [major]
        rw [mul_pow]
        ring
  refine ⟨he, ?_⟩
  rw [← tsum_even_add_odd hEven hOdd]
  have h₀ := hEven.tsum_le_tsum hE hsumMajor.summable
  have h₁ : (∑' j : ℕ, e (2*j+1)) ≤ 0 := tsum_nonpos hod
  have hsMajor : HasSum major ((a*r^5/16)*(1-9*r^10)⁻¹) := hsumMajor
  rw [hsMajor.tsum_eq] at h₀
  have h₂ : (a*r^5/16)*(1-9*r^10)⁻¹ ≤ a*r^3/23 := by
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (sub_pos.mpr ht)).2
    have hden : (23/32 : ℝ) ≤ 1-9*r^10 := by linarith
    have hpow : r^5 ≤ r^3/2 := by
      calc
        r^5 = r^3*r^2 := by ring
        _ ≤ r^3*(1/2) := mul_le_mul_of_nonneg_left hr₂ (by positivity)
        _ = _ := by ring
    nlinarith only [mul_le_mul_of_nonneg_left hpow ha,
      mul_le_mul_of_nonneg_left hden (show 0 ≤ a*r^3 by positivity)]
  linarith only [h₀, h₁, h₂]

private theorem power_symbol_gap_all_bases (p : ℕ) (hp : 2 ≤ p) (θ : ℝ) :
    let r : ℝ := (Real.sqrt (p : ℝ))⁻¹
    (1 + Real.cos θ)*r^3*(1/20 - 1/23) ≤ symbol p θ - symbol p π := by
  let r : ℝ := (Real.sqrt (p : ℝ))⁻¹
  let L : ℝ := Real.log p
  let T := 1 - eulerMascheroniConstant + Real.log (2*π)
  let C := π^2/36
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp₀ : (0 : ℝ) < p := by linarith
  have hroot := Real.sqrt_pos.mpr hp₀
  have hr₀ : 0 < r := inv_pos.mpr hroot
  have hr₂eq : r^2 = (p : ℝ)⁻¹ := by
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hp₀.le]
  have hr₂ : r^2 ≤ 1/2 := by rw [hr₂eq, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) hp₂
  have hr₁ : r < 1 := by nlinarith [sq_nonneg (r-1)]
  have hr₃ : r^3 ≤ 3/8 := by
    have hh : r ≤ 3/4 := by nlinarith [sq_nonneg (r-3/4)]
    calc
      _ = r*r^2 := by ring
      _ ≤ (3/4)*(1/2) := mul_le_mul hh hr₂ (by positivity) (by norm_num)
      _ = _ := by norm_num
  have hL : 0 ≤ L := Real.log_nonneg (by linarith)
  have hL' : L ≤ r⁻¹-r := by
    have hu := log_reciprocal_bound hr₀ hr₁.le
    have hlog : 2 * Real.log r = -L := by
      have h := Real.log_pow r 2
      rw [hr₂eq, Real.log_inv] at h
      simpa [L] using h.symm
    linarith
  have hT : 2 ≤ T := by
    have h₀ := Real.log_le_log (by norm_num : (0 : ℝ) < 2*3)
      (show 2*(3 : ℝ) ≤ 2*π by linarith [Real.pi_gt_three])
    rw [Real.log_mul (by norm_num) (by norm_num)] at h₀
    dsimp [T]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, eulerMascheroniConstant_lt_two_thirds]
  have hscale (k : ℕ) : r^k * ((p : ℝ)^k) = Real.sqrt ((p : ℝ)^k) := by
    have hR : r * (p : ℝ) = Real.sqrt (p : ℝ) := by
      calc
        r*(p : ℝ) = r*(Real.sqrt (p : ℝ))^2 := by rw [Real.sq_sqrt hp₀.le]
        _ = _ := by dsimp [r]; field_simp [hroot.ne']
    rw [← mul_pow, hR]
    simp only [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul_natCast hp₀.le, ← Real.rpow_natCast_mul hp₀.le, mul_comm]
  let δ (n : ℕ) := r^(n+1)*(T+((n+1 : ℕ) : ℝ)*L) + C*r^(3*(n+1)) -
    2 * powerCoeff p (n+1)
  have hδ (n : ℕ) : 0 ≤ δ n ∧ δ n ≤ r^(5*(n+1))/16 := by
    let k := n+1
    have hq : 1 ≤ p^k := one_le_pow₀ (by omega : 1 ≤ p)
    have hb := Set.mem_Icc.mp (autocorrelation_integer_correction (p^k) hq)
    rw [Nat.cast_pow, Real.log_pow] at hb
    have hexpr : δ n = (2*r^k) * (π^2/(72*(p : ℝ)^k) -
      ((p : ℝ)^k * autocorrelation (((p : ℝ)^k)⁻¹) -
        (1 - eulerMascheroniConstant + log (2*π) + (k : ℝ)*log p)/2)) := by
      have hqR : (p : ℝ)^k ≠ 0 := pow_ne_zero _ hp₀.ne'
      have hs' : (1 / (p : ℝ)^k) = r^(2*k) := by
        rw [pow_mul, hr₂eq, inv_pow, one_div]
      change r^k*(T+(k : ℝ)*L)+C*r^(3*k)-2*powerCoeff p k = _
      unfold powerCoeff
      rw [← hscale, show π^2/(72*(p : ℝ)^k) = (π^2/72)*(1/(p : ℝ)^k) by field_simp, hs',
        show 3*k = k+2*k by omega, pow_add]
      dsimp [T, L, C]
      ring
    rw [hexpr]
    refine ⟨mul_nonneg (by positivity) hb.1, ?_⟩
    have hcalc : (2*r^k) * (1 / (24 * ((p : ℝ)^k)^3)) = r^(7*k)/12 := by
      rw [show (1 : ℝ)/(24*((p : ℝ)^k)^3) = (1/24) * (((p : ℝ)^k)⁻¹)^3 by
        field_simp, ← inv_pow, ← hr₂eq, ← pow_mul, ← pow_mul,
        show 7*k = k+(2*k)*3 by omega, pow_add]
      ring
    refine (mul_le_mul_of_nonneg_left hb.2 (by positivity : 0 ≤ 2*r^k)).trans ?_
    rw [hcalc, show 7*k = 5*k+2*k by omega, pow_add]
    have hsmall : r^(2*k) ≤ 1/2 := by
      exact (pow_le_pow_of_le_one hr₀.le hr₁.le (by dsimp [k]; omega)).trans hr₂
    calc
      _ ≤ r^(5*k)*(1/2)/12 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsmall (by positivity)) (by norm_num)
      _ ≤ _ := by nlinarith only [pow_nonneg hr₀.le (5*k)]
  let x := θ-π
  have hx₁ : x+π = θ := by dsimp [x]; ring
  have hx₂ : Real.cos x = -Real.cos θ := by simp [x, Real.cos_sub]
  have hδsum := cosine_deficit_bound hr₀.le hr₁ hr₂ δ hδ x
  dsimp only at hδsum
  rw [hx₁, hx₂] at hδsum
  let Δ (k : ℕ) := Real.cos ((k : ℝ)*θ)-Real.cos ((k : ℝ)*π)
  let main (k : ℕ) := r^k*(T+(k : ℝ)*L)*Δ k
  let corr (k : ℕ) := C*(r^3)^k*Δ k
  let err (k : ℕ) := δ k * Δ (k+1)
  let F (u : ℝ) := T*((1-r*u)/(1+r^2-2*r*u)) + L*(r*((1+r^2)*u-2*r)/(1+r^2-2*r*u)^2)
  let G (u : ℝ) := C*((1-r^3*u)/(1+(r^3)^2-2*r^3*u))
  have hm (θ' : ℝ) : HasSum (fun k : ℕ => r^k*(T+(k : ℝ)*L)*Real.cos ((k : ℝ)*θ'))
      (F (Real.cos θ')) := geometric_cosine_moments hr₀.le hr₁ T L θ'
  have hg (θ' : ℝ) : HasSum (fun k : ℕ => C*(r^3)^k*Real.cos ((k : ℝ)*θ')) (G (Real.cos θ')) := by
    have h := geometric_cosine_moments (pow_nonneg hr₀.le 3) (show r^3 < 1 by linarith)
      C 0 θ'
    dsimp only at h
    simp only [mul_zero, add_zero, zero_mul] at h
    change HasSum (fun k : ℕ => (r^3)^k*C*Real.cos ((k : ℝ)*θ')) (G (Real.cos θ')) at h
    refine h.congr_fun ?_
    intro k
    ring
  have hsm : HasSum main (F (Real.cos θ)-F (-1)) := by
    convert (hm θ).sub (hm π) using 1
    · ext k
      dsimp [main, Δ]
      ring
    · rw [Real.cos_pi]
  have hsg : HasSum corr (G (Real.cos θ)-G (-1)) := by
    convert (hg θ).sub (hg π) using 1
    · ext k
      dsimp [corr, Δ]
      ring
    · rw [Real.cos_pi]
  have hmShift : HasSum (fun n : ℕ => main (n+1)) (F (Real.cos θ)-F (-1)) := by
    apply (hasSum_nat_add_iff 1).mpr
    simpa [main, Δ] using hsm
  have hgShift : HasSum (fun n : ℕ => corr (n+1)) (G (Real.cos θ)-G (-1)) := by
    apply (hasSum_nat_add_iff 1).mpr
    simpa [corr, Δ] using hsg
  have hδsum' : Summable err ∧ (∑' n, err n) ≤ (1+Real.cos θ)*r^3/23 := by
    simpa only [sub_neg_eq_add] using hδsum
  have hcol : HasSum (fun n : ℕ => 2 * powerCoeff p (n+1)*Δ (n+1))
      ((F (Real.cos θ)-F (-1)) + (G (Real.cos θ)-G (-1)) - ∑' n, err n) := by
    refine ((hmShift.add hgShift).sub hδsum'.1.hasSum).congr_fun ?_
    intro n
    simp only [main, corr, err, δ, ← pow_mul]
    ring
  have hraw (θ' : ℝ) := ((power_synthesis_sharp p hp).1 θ').of_norm
  have hraw' (θ' : ℝ) : Summable (fun n : ℕ =>
      powerCoeff p (n+1)*Real.cos (((n+1 : ℕ) : ℝ)*θ')) := hraw θ'
  have hsym : symbol p θ - symbol p π = ∑' n, 2 * powerCoeff p (n+1)*Δ (n+1) := by
    unfold symbol
    simp only [Δ, mul_sub, mul_assoc]
    rw [( (hraw' θ).mul_left 2).tsum_sub ((hraw' π).mul_left 2), tsum_mul_left, tsum_mul_left]
    ring
  rw [hsym, hcol.tsum_eq]
  have hmain : 0 ≤ F (Real.cos θ)-F (-1) := cosine_moment_gap hr₀ hr₁ hT hL hL' θ
  have hcorr : (1+Real.cos θ)*r^3/20 ≤ G (Real.cos θ)-G (-1) :=
    geometric_correction_gap hr₀.le hr₃ θ
  change (1+Real.cos θ)*r^3*(1/20-1/23) ≤ _
  linarith only [hmain, hcorr, hδsum'.2]

/-- For every allowed integer base, the alternating phase is the unique minimizer and
its value is the sharp lower bound for the actual half-line synthesis. -/
theorem power_synthesis_sharp_at_pi_all_bases (p : ℕ) (hp : 2 ≤ p) :
    (∀ θ ∈ Icc (0 : ℝ) (2 * π), θ ≠ π → symbol p π < symbol p θ) ∧
    IsGreatest {m : ℝ | ∀ N (c : EuclideanSpace ℂ (Fin N)),
      SupportsPower p N c →
      m * (∑ i : Fin N, ‖c i‖ ^ 2 / ((i.val + 1 : ℕ) : ℝ)) ≤
        ‖D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance.synthesis N c‖ ^ 2}
      (symbol p π) := by
  have hstrict (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) (2*π)) (hne : θ ≠ π) :
      symbol p π < symbol p θ := by
    let x := θ-π
    have hc : Real.cos x = -Real.cos θ := by simp [x, Real.cos_sub]
    have hx : -(2*π) < x ∧ x < 2*π := by
      dsimp [x]
      constructor <;> linarith [hθ.1, hθ.2, Real.pi_pos]
    have ht : 0 < 1+Real.cos θ := by
      have hc' : Real.cos x < 1 := lt_of_le_of_ne (Real.cos_le_one _)
        (fun h => hne (sub_eq_zero.mp ((Real.cos_eq_one_iff_of_lt_of_lt hx.1 hx.2).mp h)))
      linarith
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have h := power_symbol_gap_all_bases p hp θ
    dsimp only at h
    have hb : 0 < (1+Real.cos θ)*((Real.sqrt (p : ℝ))⁻¹)^3*(1/20-1/23) :=
      mul_pos (mul_pos ht (by positivity)) (by norm_num)
    linarith only [h, hb]
  have hπ : π ∈ Icc (0 : ℝ) (2*π) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  obtain ⟨θ, hθ, hmin, hgreat⟩ := (power_synthesis_sharp p hp).2.2
  have heq : θ = π := by
    by_contra hne
    exact (not_lt_of_ge (hmin hπ)) (hstrict θ hθ hne)
  exact ⟨hstrict, heq ▸ hgreat⟩

#print axioms power_synthesis_sharp_at_pi_all_bases

end D5.S3.Observer.Hilbert.NymanPhaseEnclosure
