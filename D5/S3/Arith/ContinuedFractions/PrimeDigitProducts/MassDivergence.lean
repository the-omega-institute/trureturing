/- GID: D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/MassDivergence
   generality: I
   mirror-B: D5/B/S3/Arith/ContinuedFractions/PrimeDigitProducts/MassDivergence
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Divergence of pair-event masses at the continued-fraction scale. -/

import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Digits
import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Excursions
import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.PrimeMass
import D5.S3.Weil.Mertens.Third
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.InvLog
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Divergence of pair-event masses at the continued-fraction scale
-/


section

open Filter Asymptotics Topology
open scoped BigOperators

namespace PrimeDigitProducts

/-- The frozen second-Mertens estimate supplies the leading order of the finite
reciprocal-prime sum in the indexing used by the product cylinders. -/
theorem primeReciprocal_bounds :
    ∀ᶠ x : ℝ in atTop,
      Real.log (Real.log x) / 2 ≤
        (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) ∧
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) ≤ 2 * Real.log (Real.log x) := by
  have hE : Tendsto Mertens.E₂p atTop (𝓝 0) :=
    (isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hL := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hE.eventually_lt_const (show (0 : ℝ) < 1 by norm_num),
    hE.eventually_const_lt (show (-1 : ℝ) < 0 by norm_num),
    hL.eventually_ge_atTop (2 * (|Mertens.M| + 1))] with x hu hl hlarge
  change 2 * (|Mertens.M| + 1) ≤ Real.log (Real.log x) at hlarge
  have hset : (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime = Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩
  change (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
    Real.log (Real.log x) - Mertens.M < 1 at hu
  change -1 < (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p) -
    Real.log (Real.log x) - Mertens.M at hl
  rw [hset] at hu hl
  constructor <;> linarith [le_abs_self Mertens.M, neg_abs_le Mertens.M, abs_nonneg Mertens.M]

end PrimeDigitProducts

end


section

open Filter Set Topology MeasureTheory
open scoped BigOperators

namespace PrimeDigitProducts

private theorem one_lt_log {x : ℝ} (hx : 3 ≤ x) : 1 < Real.log x := by
  simpa only [Real.log_exp] using
    Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_three.trans_le hx)

private noncomputable def logTerm (r : ℕ) (x : ℝ) : ℝ :=
  (x * Real.log x * (Real.log (Real.log x)) ^ r)⁻¹

private theorem logTerm_pos (r : ℕ) {x : ℝ} (hx : 3 ≤ x) : 0 < logTerm r x := by
  have hxpos : 0 < x := by positivity
  have hlog : 0 < Real.log x := zero_lt_one.trans (one_lt_log hx)
  have hloglog : 0 < Real.log (Real.log x) := Real.log_pos (one_lt_log hx)
  unfold logTerm
  positivity

private theorem logTerm_antitone (r : ℕ) : AntitoneOn (logTerm r) (Ici (3 : ℝ)) := by
  intro x hx y hy hxy
  have hx' : 3 ≤ x := hx
  have hxpos : 0 < x := by positivity
  have hlog : 0 < Real.log x := zero_lt_one.trans (one_lt_log hx')
  have hloglog := Real.log_pos (one_lt_log hx')
  have hypos : 0 ≤ y := hxpos.le.trans hxy
  have hly : 0 ≤ Real.log y := hlog.le.trans (Real.log_le_log hxpos hxy)
  have hl := Real.log_le_log hxpos hxy
  have hll := Real.log_le_log hlog hl
  apply inv_anti₀ (by positivity : 0 < x * Real.log x * (Real.log (Real.log x)) ^ r)
  gcongr <;> positivity

private theorem hasDerivAt_loglog {x : ℝ} (hx : 3 ≤ x) :
    HasDerivAt (fun y : ℝ => Real.log (Real.log y)) ((x * Real.log x)⁻¹) x := by
  have h1 : x ≠ 0 := (by positivity : 0 < x).ne'
  have h2 := (zero_lt_one.trans (one_lt_log hx)).ne'
  simpa only [Function.comp_def, mul_inv, mul_comm] using
    (Real.hasDerivAt_log h2).comp x (Real.hasDerivAt_log h1)

private theorem hasDerivAt_logloglog {x : ℝ} (hx : 3 ≤ x) :
    HasDerivAt (fun y : ℝ => Real.log (Real.log (Real.log y))) (logTerm 1 x) x := by
  have h := (Real.log_pos (one_lt_log hx)).ne'
  simpa only [Function.comp_def, logTerm, pow_one, mul_inv, mul_comm] using
    (Real.hasDerivAt_log h).comp x (hasDerivAt_loglog hx)

private theorem integral_logTerm_eq
    {F : ℝ → ℝ} {r : ℕ} (hF : ∀ x ≥ 3, HasDerivAt F (logTerm r x) x)
    {b : ℝ} (hb : 3 ≤ b) :
    (∫ x in (3 : ℝ)..b, logTerm r x) = F b - F 3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
  · intro x hx
    rw [uIcc_of_le hb] at hx
    exact hF x hx.1
  · apply IntegrableOn.intervalIntegrable
    rw [uIcc_of_le hb]
    exact ((logTerm_antitone r).mono (show Icc 3 b ⊆ Ici 3 from fun _ hx => hx.1)
      ).integrableOn_isCompact isCompact_Icc

private theorem not_summable_logTerm_one :
    ¬ Summable (fun n : ℕ => ((n : ℝ) * Real.log n * Real.log (Real.log n))⁻¹) := by
  suffices h : ¬ Summable (fun n : ℕ => logTerm 1 n) by
    simpa only [logTerm, pow_one] using h
  rw [← summable_nat_add_iff 3]
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg fun n => (logTerm_pos 1 (by simp)).le).2
  have hshift : Tendsto (fun n : ℕ => (3 : ℝ) + n) atTop atTop :=
    tendsto_atTop_mono (fun n => show (n : ℝ) ≤ 3 + n by linarith) tendsto_natCast_atTop_atTop
  have hlog := tendsto_atTop_add_const_right atTop (-Real.log (Real.log (Real.log 3)))
    (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp hshift)))
  apply tendsto_atTop_mono _ hlog
  intro n
  have hn : (3 : ℝ) ≤ 3 + (n : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have h := ((logTerm_antitone 1).mono (show Icc (3 : ℝ) (3 + ↑n) ⊆ Ici 3 from
    fun _ hx => hx.1)).integral_le_sum (a := n)
  rw [integral_logTerm_eq (fun _ hx => hasDerivAt_logloglog hx) hn] at h
  simpa only [Nat.cast_add, Nat.cast_ofNat, Function.comp_def, add_comm (3 : ℝ), sub_eq_add_neg] using h

end PrimeDigitProducts

end


section

open Filter MeasureTheory Real
open scoped BigOperators ENNReal

namespace PrimeDigitProducts

/-- The prime-pair minorant has divergent sum whenever the thresholds
eventually lie between `j` and `K * j * (log (log j)) ^ 2`. -/
private theorem not_summable_prime_pair_minorant {t : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (ht : ∀ᶠ j : ℕ in atTop, (j : ℝ) ≤ t j ∧
      t j ≤ K * ((j : ℝ) * log (log j) ^ 2)) :
    ¬ Summable (fun j => (1 / 8 : ℝ) *
      ((log 2 / (256 * t j * log (t j))) *
        (∑ q ∈ Nat.primesLE ⌊√(t j)⌋₊, (1 : ℝ) / q))) := by
  have htend : Tendsto t atTop atTop :=
    tendsto_atTop_mono' atTop (ht.mono fun _ h => h.1) tendsto_natCast_atTop_atTop
  have hL_tend : Tendsto (fun j : ℕ => log (log (j : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let c : ℝ := log 2 / (4 * (256 * K * 4))
  have hc : 0 < c := div_pos (log_pos one_lt_two) (by positivity)
  have hbound : ∀ᶠ j : ℕ in atTop,
      0 ≤ c * (((j : ℝ) * log j * log (log j))⁻¹) ∧
      c * (((j : ℝ) * log j * log (log j))⁻¹) ≤
        (log 2 / (256 * t j * log (t j))) *
          (∑ q ∈ Nat.primesLE ⌊√(t j)⌋₊, (1 : ℝ) / q) := by
    filter_upwards [ht, (tendsto_sqrt_atTop.comp htend).eventually primeReciprocal_bounds,
      hL_tend.eventually_ge_atTop (2 * log 2 + 1),
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max 3 K)] with
        j hj hpr hL hjlarge
    let x : ℝ := j
    let L : ℝ := log (log x)
    change 2 * log 2 + 1 ≤ L at hL
    have hx3 : 3 ≤ x := (le_max_left _ _).trans hjlarge
    have hKx : K ≤ x := (le_max_right _ _).trans hjlarge
    have hx : 0 < x := by linarith
    have hl : 0 < log x := log_pos (by linarith)
    have hlog2 : 0 < log (2 : ℝ) := log_pos one_lt_two
    have hLpos : 0 < L := by linarith
    have htpos : 0 < t j := hx.trans_le hj.1
    have hlogt : 0 < log (t j) := hl.trans_le (log_le_log hx hj.1)
    have hLx : L ≤ x :=
      ((log_le_sub_one_of_pos hl).trans (sub_le_self _ zero_le_one)).trans
        ((log_le_sub_one_of_pos hx).trans (sub_le_self _ zero_le_one))
    have ht4 : t j ≤ x ^ 4 := calc
      t j ≤ K * (x * L ^ 2) := hj.2
      _ ≤ x * (x * x ^ 2) := by gcongr
      _ = x ^ 4 := by ring
    have hlogupper : log (t j) ≤ 4 * log x := by
      simpa only [log_pow, Nat.cast_ofNat] using log_le_log htpos ht4
    have hsqrtlog : log (log (√(t j))) = log (log (t j)) - log 2 := by
      rw [log_sqrt htpos.le, log_div hlogt.ne' (by norm_num)]
    have hsqrtlower : L / 4 ≤ ∑ q ∈ Nat.primesLE ⌊√(t j)⌋₊, (1 : ℝ) / q := by
      have hmono : L ≤ log (log (t j)) := log_le_log hl (log_le_log hx hj.1)
      have h := hpr.1
      simp only [Function.comp_apply, hsqrtlog] at h
      exact (show L / 4 ≤ (log (log (t j)) - log 2) / 2 by linarith).trans h
    have hdenom : 256 * t j * log (t j) ≤ 256 * K * 4 * (x * log x * L) * L := calc
      _ ≤ 256 * (K * (x * L ^ 2)) * (4 * log x) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left hj.2 (by norm_num))
          hlogupper hlogt.le (by positivity)
      _ = _ := by ring
    change 0 ≤ c * (x * log x * L)⁻¹ ∧
      c * (x * log x * L)⁻¹ ≤ (log 2 / (256 * t j * log (t j))) * _
    refine ⟨by positivity, ?_⟩
    calc
      c * (x * log x * L)⁻¹ =
          (log 2 / (256 * K * 4 * (x * log x * L) * L)) * (L / 4) := by
        dsimp [c]
        field_simp
      _ ≤ (log 2 / (256 * t j * log (t j))) * (L / 4) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left hlog2.le (by positivity) hdenom) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrtlower (by positivity)
  intro hsum
  have hsum' := (summable_mul_left_iff (by norm_num : (1 / 8 : ℝ) ≠ 0)).mp hsum
  apply not_summable_logTerm_one
  apply (summable_mul_left_iff hc.ne').mp
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hbound
  apply (summable_nat_add_iff J).mp
  exact ((summable_nat_add_iff J).mpr hsum').of_nonneg_of_le
    (fun j => (hJ (j + J) (by omega)).1)
    (fun j => (hJ (j + J) (by omega)).2)

/-- On the odd sum lengths the scale at each positive threshold multiple is
within fixed factors of the ordinary scale. -/
private theorem odd_lawScale_bounds (m : ℕ) :
    ∀ᶠ j : ℕ in atTop, (j : ℝ) ≤ ((m : ℝ) + 1) * lawScale (2 * j + 1) ∧
      ((m : ℝ) + 1) * lawScale (2 * j + 1) ≤
        (12 * ((m : ℝ) + 1)) * ((j : ℝ) * log (log j) ^ 2) := by
  have hL_tend : Tendsto (fun j : ℕ => log (log (j : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (3 : ℕ), hL_tend.eventually_ge_atTop (log 2 + 1)] with j hj hL
  let x : ℝ := j
  let y : ℝ := (2 * j + 1 : ℕ)
  let L : ℝ := log (log x)
  change log 2 + 1 ≤ L at hL
  have hx3 : 3 ≤ x := by
    dsimp [x]
    exact_mod_cast hj
  have hx : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hxy : x ≤ y := by
    dsimp [x, y]
    exact_mod_cast (show j ≤ 2 * j + 1 by omega)
  have hy3 : y ≤ 3 * x := by dsimp [x, y]; push_cast; linarith
  have hy2 : y ≤ x ^ 2 := hy3.trans (by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx3)])
  have hly : log y ≤ 2 * log x := by
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (hx.trans_le hxy) hy2
  have hLL : L ≤ log (log y) := log_le_log hl (log_le_log hx hxy)
  have hLL' : log (log y) ≤ 2 * L := calc
    _ ≤ log (2 * log x) := log_le_log (hl.trans_le (log_le_log hx hxy)) hly
    _ = log 2 + L := log_mul (by norm_num) hl.ne'
    _ ≤ _ := by linarith
  have hL1 : 1 ≤ L := by linarith [log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hsq : (1 : ℝ) ≤ log (log y) ^ 2 := by
    have h : 1 ≤ log (log y) := hL1.trans hLL
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) h 2
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg m)
  rw [lawScale, ite_eq_left (show 3 ≤ 2 * j + 1 by omega)]
  change x ≤ ((m : ℝ) + 1) * (y * log (log y) ^ 2) ∧
    ((m : ℝ) + 1) * (y * log (log y) ^ 2) ≤ (12 * ((m : ℝ) + 1)) * (x * L ^ 2)
  constructor
  · calc
      x = 1 * (x * 1) := by ring
      _ ≤ _ := by gcongr
  · calc
      _ ≤ ((m : ℝ) + 1) * ((3 * x) * (2 * L) ^ 2) := by
        gcongr
        linarith
      _ = _ := by ring

/-- The exact divergence premise of the literal arXiv v1 refutation. -/
theorem actual_gauss_product_mass_divergence :
    ∀ m : ℕ, ¬ Summable (fun j => unitLebesgue.real
      (firstProductExceedance (((m : ℝ) + 1) * lawScale (2 * j + 1)))) := by
  intro m
  let t : ℕ → ℝ := fun j => ((m : ℝ) + 1) * lawScale (2 * j + 1)
  have htend : Tendsto t atTop atTop :=
    tendsto_atTop_mono' atTop ((odd_lawScale_bounds m).mono fun _ h => h.1)
      tendsto_natCast_atTop_atTop
  exact not_summable_mass_of_prime_pair_cylinders
    (E := fun j => firstProductExceedance (t j)) (C := 1 / 8) htend (by norm_num)
    (Filter.Eventually.of_forall fun j =>
      firstProductExceedance_prime_pair_lower
        (mul_nonneg (by positivity) (lawScale_pos (2 * j + 1)).le))
    (not_summable_prime_pair_minorant (by positivity) (odd_lawScale_bounds m))

end PrimeDigitProducts

end
