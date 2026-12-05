/- GID: D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/UpperTail
   generality: I
   mirror-B: D5/B/S3/Arith/ContinuedFractions/PrimeDigitProducts/UpperTail
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A fixed upper-tail estimate for sums of adjacent prime digit products. -/

import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Digits
import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.GaussMeasure
import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.MassDivergence
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.Positivity

/-!
# A fixed upper-tail estimate for sums of adjacent prime digit products
-/


section

open MeasureTheory
open scoped BigOperators ENNReal

namespace PrimeDigitProducts

/-- If a nonnegative sum reaches a threshold, capping its individual terms at
that threshold still leaves the sum at least that large. -/
private theorem threshold_le_sum_capped {ι : Type*} (s : Finset ι)
    {f : ι → ℝ≥0∞} {t : ℝ≥0∞} (h : t ≤ ∑ i ∈ s, f i) :
    t ≤ ∑ i ∈ s, min t (f i) := by
  by_cases ht : ∃ i ∈ s, t ≤ f i
  · obtain ⟨i, hi, hfi⟩ := ht
    calc
      t = min t (f i) := (min_eq_left hfi).symm
      _ ≤ _ := Finset.single_le_sum (f := fun j => min t (f j)) (fun _ _ => zero_le) hi
  · convert h using 1
    exact Finset.sum_congr rfl (fun i hi => min_eq_right (le_of_not_ge fun h => ht ⟨i, hi, h⟩))

/-- Markov's inequality applied to the sum of capped terms controls the tail
of the original sum even when the original terms have infinite expectation. -/
private theorem measure_sum_ge_le_capped_integrals {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ι → Ω → ℝ≥0∞} (s : Finset ι)
    (hf : ∀ i ∈ s, Measurable (f i)) {t : ℝ≥0∞} :
    t * μ {x | t ≤ ∑ i ∈ s, f i x} ≤ ∑ i ∈ s, ∫⁻ x, min t (f i x) ∂μ := by
  have hc (i : ι) (hi : i ∈ s) : Measurable (fun x => min t (f i x)) :=
    measurable_const.min (hf i hi)
  have hsum : Measurable (fun x => ∑ i ∈ s, min t (f i x)) :=
    Finset.measurable_sum s hc
  calc
    _ ≤ t * μ {x | t ≤ ∑ i ∈ s, min t (f i x)} :=
      by
        have hsub : {x | t ≤ ∑ i ∈ s, f i x} ⊆ {x | t ≤ ∑ i ∈ s, min t (f i x)} :=
          fun x hx => threshold_le_sum_capped s (f := fun i => f i x) hx
        exact mul_right_mono (measure_mono (μ := μ) hsub)
    _ ≤ ∫⁻ x, ∑ i ∈ s, min t (f i x) ∂μ := mul_meas_ge_le_lintegral hsum t
    _ = _ := lintegral_finsetSum s hc

/-- A capped product of two positive integer-valued digits is bounded by the
product of their individually capped values, whenever the cap is at least one. -/
private theorem capped_nat_product_le {a b : ℕ} {t : ℝ} (ht : 1 ≤ t) :
    min t ((a : ℝ) * b) ≤ min t (a : ℝ) * min t (b : ℝ) := by
  by_cases ha : a = 0
  · simp [ha, zero_le_one.trans ht]
  by_cases hb : b = 0
  · simp [hb, zero_le_one.trans ht]
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr ha
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hb
  by_cases ha'' : (a : ℝ) ≤ t
  · rw [min_eq_right ha'']
    by_cases hb'' : (b : ℝ) ≤ t
    · rw [min_eq_right hb'']
      exact min_le_right _ _
    · rw [min_eq_left (le_of_not_ge hb'')]
      exact (min_le_left _ _).trans
        (by simpa using mul_le_mul_of_nonneg_right ha' (zero_le_one.trans ht))
  · rw [min_eq_left (le_of_not_ge ha'')]
    exact (min_le_left _ _).trans
      (by simpa using mul_le_mul_of_nonneg_left (le_min ht hb') (zero_le_one.trans ht))

end PrimeDigitProducts

end


section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace PrimeDigitProducts

private theorem adjacentProduct_zero_iterate_tail (j : ℕ) (x : ℝ) :
    adjacentProduct 0 (gauss^[j] x) = adjacentProduct j x := by
  unfold adjacentProduct selectedDigit
  simp only [zero_add, ← Function.iterate_add_apply,
    Nat.add_comm 1 j]

private theorem selectedDigit_prime_of_ne_zero {j : ℕ} {x : ℝ}
    (h : selectedDigit j x ≠ 0) : (selectedDigit j x).Prime := by
  by_cases hp : Nat.Prime ⌊(gauss^[j] x)⁻¹⌋₊
  · simp [selectedDigit, hp]
  · exact False.elim (h (by simp [selectedDigit, hp]))

private noncomputable def primeCapWeight (N p : ℕ) : ℝ≥0∞ :=
  if p.Prime then ENNReal.ofReal (min (N : ℝ) p / (p : ℝ)^2) else 0

private theorem capped_gauss_product (N : ℕ) (hN : 1 ≤ N) (j : ℕ) :
    (∫⁻ x, min (N : ℝ≥0∞) (adjacentProduct j x : ℝ≥0∞) ∂GaussGeometry.gaussMeasure)
      ≤ ENNReal.ofReal ((Real.log 2)⁻¹) * (∑' p, primeCapWeight N p)^2 := by
  let f : ℕ × ℕ → ℝ≥0∞ := fun ab => min (N : ℝ≥0∞) ((ab.1 * ab.2 : ℕ) : ℝ≥0∞)
  let g : ℝ → ℕ × ℕ := fun x => (selectedDigit 0 x, selectedDigit 1 x)
  have hf : Measurable f := measurable_of_countable f
  have hg : Measurable g := (measurable_selectedDigit 0).prodMk (measurable_selectedDigit 1)
  have hshift :
      (∫⁻ x, min (N : ℝ≥0∞) (adjacentProduct j x : ℝ≥0∞) ∂GaussGeometry.gaussMeasure) =
      ∫⁻ x, f (g x) ∂GaussGeometry.gaussMeasure := by
    change _ = ∫⁻ x, (f ∘ g) x ∂GaussGeometry.gaussMeasure
    rw [← (GaussGeometry.gauss_measurePreserving.iterate j).lintegral_comp (hf.comp hg)]
    apply lintegral_congr fun x => ?_
    change min _ (adjacentProduct j x : ℝ≥0∞) =
      min _ (adjacentProduct 0 (gauss^[j] x) : ℝ≥0∞)
    rw [adjacentProduct_zero_iterate_tail]
  rw [hshift, ← lintegral_map hf hg, lintegral_countable']
  have hm (ab : ℕ × ℕ) :
      f ab * Measure.map g GaussGeometry.gaussMeasure {ab} ≤
        ENNReal.ofReal ((Real.log 2)⁻¹) * (primeCapWeight N ab.1 * primeCapWeight N ab.2) := by
    obtain ⟨a,b⟩ := ab
    rw [Measure.map_apply hg (measurableSet_singleton _)]
    have he : g ⁻¹' {(a, b)} = {x | selectedDigit 0 x = a ∧ selectedDigit 1 x = b} := by
      ext x
      simp [g, Prod.mk.injEq]
    rw [he]
    by_cases ha : a.Prime
    · by_cases hb : b.Prime
      · have hevent :
            GaussGeometry.gaussMeasure {x | selectedDigit 0 x = a ∧ selectedDigit 1 x = b} =
              GaussGeometry.gaussMeasure (GaussGeometry.cylinder [a, b]) :=
          GaussGeometry.two_prime_event_mass ha hb
        rw [hevent]
        have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha.pos
        have hb0 : 0 < (b : ℝ) := by exact_mod_cast hb.pos
        have hcap : (1 : ℝ) ≤ N := by exact_mod_cast hN
        have hcyl := (GaussGeometry.cylinder_two_mass ha.pos hb.pos).2
        have hden : ((a : ℝ) * b)^2 ≤
            ((a : ℝ) * b + 1) * ((a : ℝ) * b + 1 + a) := by
          rw [pow_two]
          gcongr <;> linarith
        have hmass : GaussGeometry.gaussMeasure (GaussGeometry.cylinder [a,b]) ≤
            ENNReal.ofReal ((Real.log 2)⁻¹ * (((a : ℝ) * b)^2)⁻¹) :=
          hcyl.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (inv_anti₀ (by positivity) hden) (by positivity)))
        have hmul : f (a, b) * GaussGeometry.gaussMeasure (GaussGeometry.cylinder [a, b]) ≤
            f (a, b) * ENNReal.ofReal ((Real.log 2)⁻¹ * (((a : ℝ) * b)^2)⁻¹) :=
          mul_right_mono hmass
        apply hmul.trans
        simp only [f, primeCapWeight, ite_eq_left ha, ite_eq_left hb]
        have hcast (k : ℕ) : (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := by simp
        rw [hcast N, hcast (a * b), Nat.cast_mul, ← ENNReal.ofReal_min,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ (min (N : ℝ) a * min (N : ℝ) b) *
              ((Real.log 2)⁻¹ * (((a : ℝ) * b)^2)⁻¹) :=
            mul_le_mul_of_nonneg_right (capped_nat_product_le hcap) (by positivity)
          _ = _ := by
            field_simp [ha0.ne', hb0.ne', hlog.ne']
      · by_cases hb0 : b = 0
        · simp [f, hb0]
        · have hs : {x | selectedDigit 0 x = a ∧ selectedDigit 1 x = b} = ∅ := by
            apply Set.eq_empty_iff_forall_notMem.mpr
            intro x hx
            have hx' := hx.2
            have hp := selectedDigit_prime_of_ne_zero (j := 1) (x := x)
              (by rw [hx']; exact hb0)
            exact hb (hx' ▸ hp)
          simp [hs]
    · by_cases ha0 : a = 0
      · simp [f, ha0]
      · have hs : {x | selectedDigit 0 x = a ∧ selectedDigit 1 x = b} = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro x hx
          have hx' := hx.1
          have hp := selectedDigit_prime_of_ne_zero (j := 0) (x := x)
            (by rw [hx']; exact ha0)
          exact ha (hx' ▸ hp)
        simp [hs]
  calc
    _ ≤ ∑' ab : ℕ × ℕ, ENNReal.ofReal ((Real.log 2)⁻¹) *
        (primeCapWeight N ab.1 * primeCapWeight N ab.2) := ENNReal.tsum_le_tsum hm
    _ = _ := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_prod', ← pow_two]

private theorem shifted_inverse_square (N : ℕ) (hN : 1 ≤ N) :
    ∑' k : ℕ, ENNReal.ofReal (((N : ℝ) + k + 1)^2)⁻¹ ≤ ENNReal.ofReal ((N : ℝ)⁻¹) := by
  let d (k : ℕ) : ℝ := ((N : ℝ) + k)⁻¹ - ((N : ℝ) + (k + 1 : ℕ))⁻¹
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hd (k : ℕ) : (((N : ℝ) + k + 1)^2)⁻¹ ≤ d k := by
    have hk : 0 < (N : ℝ) + k := by positivity
    simp only [d, Nat.cast_add, Nat.cast_one]
    rw [show (N : ℝ) + ((k : ℝ) + 1) = (N : ℝ) + k + 1 by ring]
    have hh : 0 < (N : ℝ) + k + 1 := by positivity
    rw [show ((N : ℝ) + k)⁻¹ - ((N : ℝ) + k + 1)⁻¹ =
          (((N : ℝ) + k) * ((N : ℝ) + k + 1))⁻¹ by
        field_simp [hk.ne', hh.ne']
        ring]
    apply inv_anti₀ (by positivity)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) hh.le
  have hd0 (k : ℕ) : 0 ≤ d k := (by positivity : 0 ≤ (((N : ℝ) + k + 1)^2)⁻¹).trans (hd k)
  calc
    _ ≤ ∑' k, ENNReal.ofReal (d k) :=
      ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hd k)
    _ ≤ _ := by
      rw [ENNReal.tsum_eq_iSup_nat]
      apply iSup_le
      intro m
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hd0 k)]
      apply ENNReal.ofReal_le_ofReal
      change (∑ k ∈ Finset.range m, (((N : ℝ) + k)⁻¹ - ((N : ℝ) + (k + 1 : ℕ))⁻¹))
        ≤ (N : ℝ)⁻¹
      rw [Finset.sum_range_sub' (fun k : ℕ => ((N : ℝ) + k)⁻¹)]
      simp only [Nat.cast_zero, add_zero]
      exact sub_le_self _ (by positivity)

private theorem primeCapWeight_bound (N : ℕ) (hN : 1 ≤ N) :
    ∑' p, primeCapWeight N p ≤
      ENNReal.ofReal (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) + 1 := by
  have hshift : HasSum (fun k : ℕ => primeCapWeight N (k + (N + 1)))
      (∑' k : ℕ, primeCapWeight N (k + (N + 1))) := ENNReal.summable.hasSum
  rw [hshift.sum_range_add.tsum_eq]
  apply add_le_add
  · rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => by positivity)]
    have hset : (Finset.range (N + 1)).filter Nat.Prime = Nat.primesLE N := by
      ext p
      simp [Nat.mem_primesLE]
    rw [← hset, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro p hp
    by_cases hprime : Nat.Prime p
    · simp only [primeCapWeight, ite_eq_left hprime]
      apply ENNReal.ofReal_le_ofReal
      have hp0 : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
      rw [min_eq_right (by exact_mod_cast (show p ≤ N by simpa using hp))]
      field_simp [hp0.ne']
      nlinarith
    · simp [primeCapWeight, hprime]
  · have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    calc
      _ ≤ ∑' k : ℕ, (N : ℝ≥0∞) *
          ENNReal.ofReal (((N : ℝ) + k + 1)^2)⁻¹ := by
        apply ENNReal.tsum_le_tsum
        intro k
        by_cases hp : Nat.Prime (k + (N + 1))
        · simp only [primeCapWeight, ite_eq_left hp]
          rw [show (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) by simp,
            ← ENNReal.ofReal_mul hN0.le]
          apply ENNReal.ofReal_le_ofReal
          rw [div_eq_mul_inv, show ((k + (N + 1) : ℕ) : ℝ) = (N : ℝ) + k + 1 by push_cast; ring]
          gcongr
          exact min_le_left _ _
        · simp [primeCapWeight, hp]
      _ ≤ (N : ℝ≥0∞) * ENNReal.ofReal ((N : ℝ)⁻¹) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_right_mono (shifted_inverse_square N hN)
      _ = 1 := by
        rw [show (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) by simp,
          ← ENNReal.ofReal_mul hN0.le, mul_inv_cancel₀ hN0.ne', ENNReal.ofReal_one]

private theorem eventual_cap_and_weight_bound :
    ∀ᶠ n : ℕ in atTop, ∃ L : ℝ, 1 ≤ L ∧ lawScale n = (n : ℝ) * L^2 ∧
      400 * lawScale n ≤ ((n^4 : ℕ) : ℝ) ∧
      (∑' p, primeCapWeight (n^4) p) ≤ ENNReal.ofReal (5 * L) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hpow : Tendsto (fun n : ℕ => ((n^4 : ℕ) : ℝ)) atTop atTop := by
    have hbase : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    apply tendsto_atTop_mono' atTop _ hbase
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    calc
      (n : ℝ) = (n : ℝ)^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hn' (by decide : 1 ≤ 4)
  filter_upwards [eventually_ge_atTop (400 : ℕ),
    hlog.eventually_ge_atTop (max 1 (Real.log 4)),
    hpow.eventually primeReciprocal_bounds] with n hn hL hM
  let L := Real.log (Real.log (n : ℝ))
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL4 : Real.log 4 ≤ L := (le_max_right _ _).trans hL
  have hn' : (400 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl0 : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hLn : L ≤ n := (Real.log_le_sub_one_of_pos hl0).trans (by
    linarith [Real.log_le_sub_one_of_pos hn0])
  have hN : 1 ≤ n^4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  refine ⟨L, hL1, ite_eq_left (show 3 ≤ n by omega), ?_, ?_⟩
  · rw [lawScale, ite_eq_left (show 3 ≤ n by omega)]
    change 400 * ((n : ℝ) * L^2) ≤ _
    push_cast
    calc
      400 * ((n : ℝ) * L^2) ≤ (n : ℝ) * ((n : ℝ) * (n : ℝ)^2) := by
        gcongr
      _ = _ := by ring
  · have hLl : Real.log (Real.log (((n^4 : ℕ) : ℝ))) = Real.log 4 + L := by
      push_cast
      rw [Real.log_pow]
      change Real.log (4 * Real.log (n : ℝ)) = _
      exact Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hl0.ne'
    refine (primeCapWeight_bound (n^4) hN).trans ?_
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal (1 : ℝ) by simp,
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun _ _ => by positivity) zero_le_one]
    apply ENNReal.ofReal_le_ofReal
    have hM' := hM.2
    rw [Nat.floor_natCast, hLl] at hM'
    linarith

private theorem gauss_tail_le_eighth (n N : ℕ) {L : ℝ} (hL : 1 ≤ L)
    (hn : lawScale n = (n : ℝ) * L^2) (hN : 1 ≤ N)
    (hcap : 400 * lawScale n ≤ (N : ℝ))
    (hw : (∑' p, primeCapWeight N p) ≤ ENNReal.ofReal (5 * L)) :
    GaussGeometry.gaussMeasure {x | (400 : ℝ) < productSum n x / lawScale n} ≤
      ENNReal.ofReal (1/8 : ℝ) := by
  let t := ENNReal.ofReal (400 * lawScale n)
  let s := {x | (400 : ℝ) < productSum n x / lawScale n}
  have ht0 : 0 < 400 * lawScale n := mul_pos (by norm_num) (lawScale_pos _)
  have htcap : t ≤ (N : ℝ≥0∞) := by simpa [t] using ENNReal.ofReal_le_ofReal hcap
  have hf (j : ℕ) : Measurable (fun x => (adjacentProduct j x : ℝ≥0∞)) :=
    (measurable_of_countable (fun k : ℕ => (k : ℝ≥0∞))).comp (measurable_adjacentProduct j)
  have hsub : s ⊆ {x | t ≤ ∑ j ∈ Finset.range n, (adjacentProduct j x : ℝ≥0∞)} := by
    intro x hx
    change (400 : ℝ) < productSum n x / lawScale n at hx
    have hx' := (lt_div_iff₀ (lawScale_pos n)).mp hx
    change t ≤ ∑ j ∈ Finset.range n, (adjacentProduct j x : ℝ≥0∞)
    unfold productSum at hx'
    have hcast (k : ℕ) : (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) := by simp
    simp_rw [hcast]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hx'.le
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2 : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ hl]
    linarith [Real.log_two_gt_d9]
  have hintegral (j : ℕ) :
      (∫⁻ x, min t (adjacentProduct j x : ℝ≥0∞) ∂GaussGeometry.gaussMeasure) ≤
        ENNReal.ofReal (50 * L^2) := by
    calc
      _ ≤ ∫⁻ x, min (N : ℝ≥0∞) (adjacentProduct j x : ℝ≥0∞) ∂GaussGeometry.gaussMeasure :=
        lintegral_mono fun _ => min_le_min htcap le_rfl
      _ ≤ ENNReal.ofReal ((Real.log 2)⁻¹) * (∑' p, primeCapWeight N p)^2 :=
        capped_gauss_product N hN j
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (5 * L))^2 := by gcongr
      _ = _ := by
        rw [← ENNReal.ofReal_pow (by linarith : 0 ≤ 5 * L),
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
  have hb : t * GaussGeometry.gaussMeasure s ≤ t * ENNReal.ofReal (1/8 : ℝ) := by
    calc
      _ ≤ t * GaussGeometry.gaussMeasure
          {x | t ≤ ∑ j ∈ Finset.range n, (adjacentProduct j x : ℝ≥0∞)} :=
        mul_right_mono (measure_mono hsub)
      _ ≤ ∑ j ∈ Finset.range n, ∫⁻ x, min t (adjacentProduct j x : ℝ≥0∞)
          ∂GaussGeometry.gaussMeasure :=
        measure_sum_ge_le_capped_integrals (Finset.range n) (fun j _ => hf j)
      _ ≤ ∑ j ∈ Finset.range n, ENNReal.ofReal (50 * L^2) :=
        Finset.sum_le_sum fun j _ => hintegral j
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, t]
        rw [← ENNReal.ofReal_mul ht0.le, hn]
        congr 1
        ring
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht0).ne' ENNReal.ofReal_ne_top).mp hb

/-- For the exact sum of consecutive prime-selected Gauss digits, the
Lebesgue upper-tail mass at 400 times the reference scale is eventually at
most one quarter. -/
private theorem eventually_unitLebesgue_fixed_upper_tail :
    ∀ᶠ n in atTop,
      unitLebesgue {x | (400 : ℝ) < productSum n x / lawScale n} ≤
        ENNReal.ofReal (1/4 : ℝ) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl' : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hcoeff : (1/2 : ℝ) ≤ (Real.log 2 * 2)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ (by positivity : 0 < Real.log 2 * 2)]
    linarith
  filter_upwards [eventual_cap_and_weight_bound, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  obtain ⟨L, hL, hscale, hcap, hw⟩ := hn
  have hN : 1 ≤ n^4 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  let s := {x | (400 : ℝ) < productSum n x / lawScale n}
  have hs : MeasurableSet s := by
    apply measurableSet_lt measurable_const
    apply Measurable.div_const
    exact Finset.measurable_sum _ (fun j _ => (measurable_of_countable ((↑) : ℕ → ℝ)).comp (measurable_adjacentProduct j))
  have ht := gauss_tail_le_eighth n (n^4) hL hscale hN hcap hw
  have h := (GaussGeometry.gaussMeasure_lebesgue_bounds hs).1
  change ENNReal.ofReal ((Real.log 2 * 2)⁻¹) * unitLebesgue s ≤ _ at h
  have hh : ENNReal.ofReal (1/2 : ℝ) * unitLebesgue s ≤
      ENNReal.ofReal (1/2 : ℝ) * ENNReal.ofReal (1/4 : ℝ) := by
    calc
      _ ≤ ENNReal.ofReal ((Real.log 2 * 2)⁻¹) * unitLebesgue s :=
        mul_left_mono (ENNReal.ofReal_le_ofReal hcoeff)
      _ ≤ _ := h
      _ ≤ ENNReal.ofReal (1/8 : ℝ) := ht
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num : 0 ≤ (1/2 : ℝ))]; norm_num
  exact (ENNReal.mul_le_mul_iff_right (by positivity) ENNReal.ofReal_ne_top).mp hh

/-- The deterministic tail hypothesis of the literal refutation reducer, with
explicit witnesses 400 and 1/4, holds eventually. -/
theorem literal_fixed_upper_tail :
    ∀ᶠ n in atTop,
      unitLebesgue {x | (400 : ℝ) < productSum n x / lawScale n} +
        ENNReal.ofReal (1/4 : ℝ) < unitLebesgue Set.univ := by
  have hu : unitLebesgue Set.univ = 1 := by simp [unitLebesgue, Real.volume_Ioo]
  filter_upwards [eventually_unitLebesgue_fixed_upper_tail] with n hn
  rw [hu]
  refine (add_le_add_left hn _).trans_lt ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  simpa using (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1 : ℝ))).2
    (by norm_num : (1/4 : ℝ) + 1/4 < 1)

end PrimeDigitProducts

end
