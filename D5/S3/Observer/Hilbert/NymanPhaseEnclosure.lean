/- GID: D5/S3/Observer/Hilbert/NymanPhaseEnclosure
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanPhaseEnclosure
   mirror-E: none(waiver:universal-hilbert-theorem)
   anchors: []
   utility: none
   digest: The alternating power symbol lies in an explicit asymmetric interval. -/

import D5.S3.Observer.Hilbert.NymanAutocorrelationEnclosure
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

end D5.S3.Observer.Hilbert.NymanPhaseEnclosure
