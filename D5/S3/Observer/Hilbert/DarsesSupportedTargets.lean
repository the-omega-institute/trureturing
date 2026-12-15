/- GID: D5/S3/Observer/Hilbert/DarsesSupportedTargets
   generality: I
   mirror-B: D5/B/S3/Observer/Hilbert/DarsesSupportedTargets
   mirror-E: none(waiver:unbounded-analytic-construction)
   anchors: []
   utility: none
   digest: Unit-supported approximants to a finite fractional-reciprocal target have positive, strictly decreasing distances to every successive span. -/

import D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct
import D5.S3.Observer.Hilbert.NymanUnitIntervalMellin
import D5.S3.Observer.Hilbert.NymanFiniteSynthesisInjective
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Supported targets for Darses's probabilistic Nyman–Beurling model

The target `q` belongs to the second fractional-reciprocal span and lies
outside the first. Supported targets approaching `q` have strictly decreasing
positive distances to the successive spans. Countable avoidance in the
closed support subspace gives a single sequence with this property at every
finite span.

The construction supplies the targets for Sébastien Darses, *Study GRH via pNB
(S'il vous plaît)*, arXiv:2612.18792v1, pp. 1–3, particularly (6)–(7) on p. 3.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.DarsesSupportedTargets

section FiniteTarget

open MeasureTheory Set
open scoped ENNReal
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct
open NymanUnitIntervalMellin (unitMeasure source source_coe_ae mellinFunctional
  mellinFunctional_source mellinFunctional_apply_representative)

abbrev RealCarrier := Lp ℝ 2 positiveMeasure

/-- The span of the first `n` fractional-reciprocal vectors. -/
def V (n : ℕ) : Submodule ℝ RealCarrier :=
  Submodule.span ℝ (Set.range fun i : Fin n => fractionalReciprocal (i.val + 1) (by omega))

/-- The finite target `ρ₁ - 2ρ_(1/2)` in the real half-line carrier. -/
def q : RealCarrier :=
  fractionalReciprocal 1 (by decide) - (2 : ℝ) • fractionalReciprocal 2 (by decide)

private theorem generator_coe_ae (a : ℕ) (ha : 1 ≤ a) :
    (fractionalReciprocal a ha : ℝ → ℝ) =ᵐ[positiveMeasure] fractionalReciprocalFn a := by
  unfold fractionalReciprocal
  exact MemLp.coeFn_toLp _

private theorem q_coe_ae :
    (q : ℝ → ℝ) =ᵐ[positiveMeasure]
      fun x => fractionalReciprocalFn 1 x - 2 * fractionalReciprocalFn 2 x := by
  unfold q
  filter_upwards [Lp.coeFn_sub (fractionalReciprocal 1 (by decide))
      ((2 : ℝ) • fractionalReciprocal 2 (by decide)),
    Lp.coeFn_smul (2 : ℝ) (fractionalReciprocal 2 (by decide)),
    generator_coe_ae 1 (by decide), generator_coe_ae 2 (by decide)] with x hsub hsm h₁ h₂
  simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsm, h₁, h₂] using hsub

private theorem generatorFn_tail (a : ℕ) (ha : 1 ≤ a) {x : ℝ} (hx : 1 < x) :
    fractionalReciprocalFn a x = 1 / ((a : ℝ) * x) :=
  NymanHalflineMellinKernel.realSourceVector_tail (a : ℝ) (by exact_mod_cast ha) hx

private theorem q_ae_zero_on_tail :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioi (1 : ℝ)), q x = 0 := by
  have hle : volume.restrict (Ioi (1 : ℝ)) ≤ positiveMeasure :=
    Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl
  filter_upwards [ae_mono hle q_coe_ae, ae_restrict_mem measurableSet_Ioi] with x hq hx
  rw [hq, generatorFn_tail 1 (by decide) hx, generatorFn_tail 2 (by decide) hx]
  norm_num only [Nat.cast_one, Nat.cast_ofNat, one_mul]
  have hx0 : x ≠ 0 := (zero_lt_one.trans hx).ne'
  field_simp [hx0]
  ring

/-- The real target vanishes almost everywhere outside the open unit interval. -/
private theorem q_supported :
    ∀ᵐ x ∂positiveMeasure, x ∉ Ioo (0 : ℝ) 1 → q x = 0 := by
  have htail := (ae_restrict_iff' measurableSet_Ioi).1 q_ae_zero_on_tail
  have hpos : ∀ᵐ x ∂positiveMeasure, x ∈ Ioi (0 : ℝ) :=
    ae_restrict_mem measurableSet_Ioi
  have hne : ∀ᵐ x ∂positiveMeasure, x ≠ (1 : ℝ) :=
    ae_mono Measure.restrict_le_self ((volume : Measure ℝ).ae_ne 1)
  filter_upwards [hpos, hne, ae_mono Measure.restrict_le_self htail] with x hx hxne hzero
  intro hunit
  rcases lt_or_gt_of_ne hxne with hlt | hgt
  · exact (hunit ⟨hx, hlt⟩).elim
  · exact hzero hgt

private theorem q_mem_V {n : ℕ} (hn : 2 ≤ n) : q ∈ V n := by
  have h₁ : fractionalReciprocal 1 (by decide) ∈ V n :=
    Submodule.subset_span ⟨⟨0, by omega⟩, rfl⟩
  have h₂ : fractionalReciprocal 2 (by decide) ∈ V n :=
    Submodule.subset_span ⟨⟨1, by omega⟩, rfl⟩
  exact (V n).sub_mem h₁ ((V n).smul_mem (2 : ℝ) h₂)

private theorem q_ae_eq_neg_one_on_half :
    ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo (1 / 2 : ℝ) 1), q x = -1 := by
  have hle : volume.restrict (Ioo (1 / 2 : ℝ) 1) ≤ positiveMeasure :=
    Measure.restrict_mono (fun _ hx => (by norm_num : (0 : ℝ) < 1 / 2).trans hx.1) le_rfl
  filter_upwards [ae_mono hle q_coe_ae, ae_restrict_mem measurableSet_Ioo] with x hq hx
  have hxpos : 0 < x := (by norm_num : (0 : ℝ) < 1 / 2).trans hx.1
  have hlo : (1 : ℝ) ≤ 1 / x := (le_div_iff₀ hxpos).2 (by simpa using hx.2.le)
  have hhi : 1 / x < (1 : ℝ) + 1 := (div_lt_iff₀ hxpos).2 (by linarith [hx.1])
  have hcell₁ := NymanFiniteSynthesisInjective.fractional_on_integer_cell 1 1
    (by simpa only [Nat.cast_one] using hlo) (by simpa only [Nat.cast_one] using hhi)
  have hcell₂ := NymanFiniteSynthesisInjective.fractional_on_integer_cell 2 1
    (by simpa only [Nat.cast_one] using hlo) (by simpa only [Nat.cast_one] using hhi)
  rw [hq]
  simp only [fractionalReciprocalFn, hcell₁, hcell₂]
  norm_num
  field_simp [hxpos.ne']
  ring

private theorem exists_on_Ioo {a b : ℝ} (hab : a < b) {p : ℝ → Prop}
    (hp : ∀ᵐ x ∂(volume : Measure ℝ).restrict (Ioo a b), p x) : ∃ x ∈ Ioo a b, p x := by
  have hm : (volume : Measure ℝ) (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae hm hp

private theorem q_not_mem_V_one : q ∉ V 1 := by
  have hV : V 1 = Submodule.span ℝ {fractionalReciprocal 1 (by decide)} := by
    unfold V
    congr 1
    ext f
    constructor
    · rintro ⟨i, rfl⟩
      rw [Fin.eq_zero i]
      exact Set.mem_singleton_iff.mpr rfl
    · intro hf
      rcases Set.mem_singleton_iff.mp hf with rfl
      exact ⟨0, rfl⟩
  rw [hV, Submodule.mem_span_singleton]
  rintro ⟨c, hc⟩
  have hrep : (q : ℝ → ℝ) =ᵐ[positiveMeasure] fun x => c * fractionalReciprocalFn 1 x := by
    rw [← hc]
    filter_upwards [Lp.coeFn_smul c (fractionalReciprocal 1 (by decide)),
      generator_coe_ae 1 (by decide)] with x hsm h₁
    simpa only [Pi.smul_apply, smul_eq_mul, h₁] using hsm
  have hsubset : Ioo (1 : ℝ) 2 ⊆ Ioi 0 := by
    intro x hx
    exact zero_lt_one.trans hx.1
  have hle : volume.restrict (Ioo (1 : ℝ) 2) ≤ positiveMeasure :=
    Measure.restrict_mono hsubset le_rfl
  have hleTail : volume.restrict (Ioo (1 : ℝ) 2) ≤ volume.restrict (Ioi (1 : ℝ)) :=
    Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  obtain ⟨x, hx, hzero, hvalue⟩ := exists_on_Ioo (by norm_num : (1 : ℝ) < 2)
    (Filter.Eventually.and (ae_mono hleTail q_ae_zero_on_tail) (ae_mono hle hrep))
  have ht : 1 < x := hx.1
  have hprod : c * (1 / x) = 0 := by
    change q x = c * fractionalReciprocalFn 1 x at hvalue
    rw [generatorFn_tail 1 (by decide) ht, Nat.cast_one, one_mul] at hvalue
    exact hvalue.symm.trans hzero
  have hc0 : c = 0 := (mul_eq_zero.mp hprod).resolve_right (by positivity)
  have hleHalf : volume.restrict (Ioo (1 / 2 : ℝ) 1) ≤ positiveMeasure :=
    Measure.restrict_mono (fun _ hy => (by norm_num : (0 : ℝ) < 1 / 2).trans hy.1) le_rfl
  obtain ⟨y, _, hy, hcy⟩ := exists_on_Ioo (by norm_num : (1 / 2 : ℝ) < 1)
    (q_ae_eq_neg_one_on_half.and (ae_mono hleHalf hrep))
  change q y = c * fractionalReciprocalFn 1 y at hcy
  rw [hc0, zero_mul, hy] at hcy
  exact (by norm_num : (-1 : ℝ) ≠ 0) hcy

theorem q_mem_shell : q ∈ V 2 ∧ q ∉ V 1 := ⟨q_mem_V le_rfl, q_not_mem_V_one⟩

/-- The restriction of the real target to `(0, 1)` with values in `ℂ`. -/
private def qUnit : NymanUnitIntervalMellin.Carrier :=
  source 1 - (2 : ℂ) • source (1 / 2)

private theorem qUnit_coe_ae : (qUnit : ℝ → ℂ) =ᵐ[unitMeasure] fun x => (q x : ℂ) := by
  have hle : unitMeasure ≤ positiveMeasure :=
    Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  unfold qUnit
  filter_upwards [Lp.coeFn_sub (source 1) ((2 : ℂ) • source (1 / 2)),
    Lp.coeFn_smul (2 : ℂ) (source (1 / 2)), source_coe_ae 1, source_coe_ae (1 / 2),
    ae_mono hle q_coe_ae] with x hsub hsm h₁ h₂ hq
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsm, h₁, h₂] at hsub
  rw [hsub, hq]
  push_cast
  simp only [fractionalReciprocalFn, Nat.cast_one, Nat.cast_ofNat, one_mul, div_div]

private theorem mellinFunctional_qUnit (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    mellinFunctional s hs qUnit =
      (2 * (((1 / 2 : ℝ) : ℂ) ^ s) - 1) * riemannZeta s / s := by
  simp only [qUnit, map_sub, map_smul, smul_eq_mul]
  rw [mellinFunctional_source 1 (by norm_num) le_rfl s hs hs1,
    mellinFunctional_source (1 / 2) (by norm_num) (by norm_num) s hs hs1,
    Complex.ofReal_one, Complex.one_cpow]
  have hhalf : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by
    norm_num [Complex.ofReal_div]
  rw [mul_sub, ← mul_div_assoc (2 : ℂ), hhalf]
  ring

private theorem mellin_integral_q (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    (∫ x in Ioo (0 : ℝ) 1, (q x : ℂ) * (x : ℂ) ^ (s - 1)) =
      (2 * (((1 / 2 : ℝ) : ℂ) ^ s) - 1) * riemannZeta s / s := by
  rw [← mellinFunctional_apply_representative s hs qUnit _ qUnit_coe_ae]
  exact mellinFunctional_qUnit s hs hs1

private theorem mellin_factor_ne_zero (s : ℂ) (hs1 : s.re < 1) :
    2 * (((1 / 2 : ℝ) : ℂ) ^ s) - 1 ≠ 0 := by
  have hpow : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ s.re := by
    simpa only [Real.rpow_one] using
      (Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hs1)
  have hnorm : 1 < ‖2 * (((1 / 2 : ℝ) : ℂ) ^ s)‖ := by
    rw [norm_mul, Complex.norm_two,
      Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  intro h
  rw [sub_eq_zero.mp h, norm_one] at hnorm
  exact (lt_irrefl (1 : ℝ)) hnorm

private theorem mellin_integral_ne_zero_of_zeta_ne_zero (s : ℂ)
    (hs : 1 / 2 < s.re) (hs1 : s.re < 1) (hz : riemannZeta s ≠ 0) :
    (∫ x in Ioo (0 : ℝ) 1, (q x : ℂ) * (x : ℂ) ^ (s - 1)) ≠ 0 := by
  have hs0 : s ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    rw [Complex.zero_re] at hre
    linarith
  rw [mellin_integral_q s hs hs1]
  exact div_ne_zero (mul_ne_zero (mellin_factor_ne_zero s hs1) hz) hs0

theorem mellin_integral_ne_zero_of_RH (hRH : RiemannHypothesis) (s : ℂ)
    (hs : 1 / 2 < s.re) (hs1 : s.re < 1) :
    (∫ x in Ioo (0 : ℝ) 1, (q x : ℂ) * (x : ℂ) ^ (s - 1)) ≠ 0 := by
  apply mellin_integral_ne_zero_of_zeta_ne_zero s hs hs1
  intro hz
  exact hs.ne' (Zeta23.RH_implies_on_line hRH ⟨hz, by linarith, hs1⟩)

end FiniteTarget

section Restriction

open MeasureTheory Set
open scoped BigOperators

/-- Two disjoint subintervals of positive measure supply distinct zeros. -/
private theorem div_sub_eq_zero_ae_Ioo (a b C c : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a b), C / t - c = 0) :
    C = 0 ∧ c = 0 := by
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  have hleft_sub : Ioo a m ⊆ Ioo a b :=
    fun t ht => (show t ∈ Ioo a b from ⟨ht.1, ht.2.trans hmb⟩)
  have hright_sub : Ioo m b ⊆ Ioo a b :=
    fun t ht => (show t ∈ Ioo a b from ⟨ham.trans ht.1, ht.2⟩)
  have hleft : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo a m), C / t - c = 0 :=
    ae_mono (Measure.restrict_mono hleft_sub le_rfl) h
  have hright : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo m b), C / t - c = 0 :=
    ae_mono (Measure.restrict_mono hright_sub le_rfl) h
  have hmeasure {u v : ℝ} (huv : u < v) : (volume : Measure ℝ) (Ioo u v) ≠ 0 := by
    intro hzero
    have hreal := Real.volume_real_Ioo_of_le huv.le
    rw [measureReal_def, hzero, ENNReal.toReal_zero] at hreal
    exact (ne_of_gt (sub_pos.mpr huv)) hreal.symm
  obtain ⟨x, hx, hzeroX⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hmeasure ham) hleft
  obtain ⟨y, hy, hzeroY⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (hmeasure hmb) hright
  have hxpos : 0 < x := ha.trans_lt hx.1
  have hypos : 0 < y := ha.trans_lt (ham.trans hy.1)
  have hCx : C = c * x := (div_eq_iff (ne_of_gt hxpos)).mp (sub_eq_zero.mp hzeroX)
  have hCy : C = c * y := (div_eq_iff (ne_of_gt hypos)).mp (sub_eq_zero.mp hzeroY)
  have hprod : c * (x - y) = 0 := by
    rw [mul_sub, ← hCx, ← hCy, sub_self]
  have hc : c = 0 := (mul_eq_zero.mp hprod).resolve_right
    (sub_ne_zero.mpr (ne_of_lt (hx.2.trans hy.1)))
  exact ⟨by simp [hCx, hc], hc⟩

/-- The natural dilation vector, expressed as a representative on the real line. -/
private def dilation (k : ℕ) (t : ℝ) : ℝ :=
  Int.fract (1 / ((k : ℝ) * t))

private def combination (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ s, c k * dilation k t

private def reciprocalSum (s : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
  ∑ k ∈ s, c k / (k : ℝ)

private theorem sum_reciprocal (s : Finset ℕ) (c : ℕ → ℝ) (t : ℝ) :
    (∑ k ∈ s, c k * (1 / ((k : ℝ) * t))) = reciprocalSum s c / t := by
  unfold reciprocalSum
  rw [div_eq_mul_inv (∑ k ∈ s, c k / (k : ℝ)) t, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← div_eq_mul_inv (c k / (k : ℝ)) t, div_div, ← mul_div_assoc, mul_one]

private theorem fract_one_div_of_one_lt {d : ℝ} (hd : 1 < d) :
    Int.fract (1 / d) = 1 / d :=
  Int.fract_eq_self.mpr
    ⟨div_nonneg zero_le_one (zero_le_one.trans hd.le),
      (div_lt_iff₀ (zero_lt_one.trans hd)).2 (by simpa using hd)⟩

private theorem dilation_on_half (k : ℕ) (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    dilation k t = 1 / ((k : ℝ) * t) - (if k = 1 then 1 else 0) := by
  have htpos : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans ht.1
  by_cases h : k = 1
  · subst k
    have hfloor : ⌊1 / t⌋ = (1 : ℤ) := by
      apply Int.floor_eq_iff.mpr
      constructor
      · norm_num only [Int.cast_one]
        exact (le_div_iff₀ htpos).2 (by simpa using ht.2.le)
      · norm_num only [Int.cast_one, one_add_one_eq_two]
        exact (div_lt_iff₀ htpos).2 (by linarith [ht.1])
    rw [ite_eq_left (show (1 : ℕ) = 1 from rfl)]
    simp only [dilation, Nat.cast_one, one_mul, Int.fract, hfloor, Int.cast_one]
  · have hk₂ : 2 ≤ k := lt_of_le_of_ne (show 1 ≤ k from hk) (fun heq => h heq.symm)
    have hk₂real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₂
    have hden : 1 < (k : ℝ) * t := by
      calc
        1 < 2 * t := by linarith [ht.1]
        _ ≤ (k : ℝ) * t := mul_le_mul_of_nonneg_right hk₂real htpos.le
    rw [dilation, fract_one_div_of_one_lt hden, ite_eq_right h, sub_zero]

private theorem combination_on_half (s : Finset ℕ) (c : ℕ → ℝ)
    (hs : ∀ k ∈ s, 0 < k) {t : ℝ} (ht : t ∈ Ioo (1 / 2 : ℝ) 1) :
    combination s c t = reciprocalSum s c / t - (if 1 ∈ s then c 1 else 0) := by
  calc
    combination s c t =
        ∑ k ∈ s, (c k * (1 / ((k : ℝ) * t)) - (if k = 1 then c k else 0)) := by
      unfold combination
      apply Finset.sum_congr rfl
      intro k hk
      rw [dilation_on_half k (hs k hk) ht, mul_sub]
      by_cases h : k = 1 <;> simp [h]
    _ = _ := by rw [Finset.sum_sub_distrib, sum_reciprocal, Finset.sum_ite_eq']

private theorem combination_on_tail (s : Finset ℕ) (c : ℕ → ℝ)
    (hs : ∀ k ∈ s, 0 < k) {t : ℝ} (ht : 1 < t) :
    combination s c t = reciprocalSum s c / t := by
  unfold combination
  rw [← sum_reciprocal]
  apply Finset.sum_congr rfl
  intro k hk
  have hkreal : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (show 1 ≤ k from hs k hk)
  have htpos : 0 < t := zero_lt_one.trans ht
  have hden : 1 < (k : ℝ) * t := calc
    1 < t := ht
    _ = 1 * t := (one_mul t).symm
    _ ≤ (k : ℝ) * t := mul_le_mul_of_nonneg_right hkreal htpos.le
  rw [dilation, fract_one_div_of_one_lt hden]

/-- Restriction to the unit interval detects vanishing of a finite real dilation combination. -/
private theorem combination_ae_zero_on_pos (s : Finset ℕ) (c : ℕ → ℝ)
    (hs : ∀ k ∈ s, 0 < k)
    (h : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 1), combination s c t = 0) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), combination s c t = 0 := by
  have hsub : Ioo (1 / 2 : ℝ) 1 ⊆ Ioo 0 1 :=
    fun _ ht => ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans ht.1, ht.2⟩
  have hhalf := ae_mono (Measure.restrict_mono hsub le_rfl) h
  have hformula : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (1 / 2) 1),
      reciprocalSum s c / t - (if 1 ∈ s then c 1 else 0) = 0 := by
    filter_upwards [hhalf, ae_restrict_mem measurableSet_Ioo] with t hz ht
    rw [← combination_on_half s c hs ht]
    exact hz
  have hC : reciprocalSum s c = 0 :=
    (div_sub_eq_zero_ae_Ioo _ _ _ _ (by norm_num) (by norm_num) hformula).1
  apply (ae_restrict_iff' measurableSet_Ioi).2
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 h,
    (volume : Measure ℝ).ae_ne 1] with t hunit htne
  intro htpos
  rcases lt_or_gt_of_ne htne with ht | ht
  · exact hunit ⟨htpos, ht⟩
  · simp [combination_on_tail s c hs ht, hC]

end Restriction

section GenericApproximation

open Filter Set
open scoped InnerProductSpace Topology

private theorem dense_compl_of_proper_submodule
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Submodule ℝ F) (hV : V ≠ ⊤) : Dense (V : Set F)ᶜ := by
  apply interior_eq_empty_iff_dense_compl.mp
  by_contra h
  exact hV (V.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Generic targets are dense in the closed support subspace. Each forbidden ambient subspace
must meet the support subspace in a proper subspace. The forms are defined on the support
subspace, so their nonvanishing hypotheses apply there. -/
private theorem dense_generic_targets [CompleteSpace H]
    {ι κ : Type*} [Countable ι] [Countable κ]
    (E : Submodule ℝ H) (hE : IsClosed (E : Set H))
    (V : ι → Submodule ℝ H) (hVclosed : ∀ i, IsClosed (V i : Set H))
    (hVproper : ∀ i, (V i).comap E.subtype ≠ ⊤)
    (L : κ → E →L[ℝ] ℝ) (hL : ∀ j, L j ≠ 0) :
    Dense {x : E | (∀ i, (x : H) ∉ V i) ∧ ∀ j, L j x ≠ 0} := by
  let : CompleteSpace E := hE.isComplete.completeSpace_coe
  let U (i : ι) : Set E := ((V i).comap E.subtype : Set E)ᶜ
  let W (j : κ) : Set E := ((L j).ker : Set E)ᶜ
  have hUopen (i : ι) : IsOpen (U i) := by
    exact ((hVclosed i).preimage continuous_subtype_val).isOpen_compl
  have hWopen (j : κ) : IsOpen (W j) := (L j).isClosed_ker.isOpen_compl
  have hUdense (i : ι) : Dense (U i) :=
    dense_compl_of_proper_submodule _ (hVproper i)
  have hWdense (j : κ) : Dense (W j) := by
    apply dense_compl_of_proper_submodule
    intro hker
    exact hL j (ContinuousLinearMap.coe_injective (LinearMap.ker_eq_top.mp hker))
  have hd : Dense ((⋂ i, U i) ∩ ⋂ j, W j) :=
    Dense.inter_of_Gδ (IsGδ.iInter_of_isOpen hUopen) (IsGδ.iInter_of_isOpen hWopen)
      (dense_iInter_of_isOpen hUopen hUdense) (dense_iInter_of_isOpen hWopen hWdense)
  refine Dense.mono ?_ hd
  intro x hx
  refine ⟨fun i => mem_iInter.mp hx.1 i, fun j hzero => ?_⟩
  exact (mem_iInter.mp hx.2 j) (LinearMap.mem_ker.mpr hzero)

/-- Choose every approximant within distance `1 / (n + 1)` of the target while avoiding
both countable families at every index. The sequence converges in the ambient Hilbert space. -/
private theorem exists_generic_target_sequence [CompleteSpace H]
    {ι κ : Type*} [Countable ι] [Countable κ]
    (E : Submodule ℝ H) (hE : IsClosed (E : Set H))
    (V : ι → Submodule ℝ H) (hVclosed : ∀ i, IsClosed (V i : Set H))
    (hVproper : ∀ i, (V i).comap E.subtype ≠ ⊤)
    (L : κ → E →L[ℝ] ℝ) (hL : ∀ j, L j ≠ 0) (x : E) :
    ∃ u : ℕ → E,
      (∀ n, dist (u n : H) (x : H) < 1 / ((n : ℝ) + 1) ∧
        (∀ i, (u n : H) ∉ V i) ∧ ∀ j, L j (u n) ≠ 0) ∧
      Tendsto (fun n => (u n : H)) atTop (𝓝 (x : H)) := by
  classical
  have hd := dense_generic_targets E hE V hVclosed hVproper L hL
  have hnear (n : ℕ) :
      ∃ y : E, dist (y : H) (x : H) < 1 / ((n : ℝ) + 1) ∧
        (∀ i, (y : H) ∉ V i) ∧ ∀ j, L j y ≠ 0 := by
    obtain ⟨y, hyball, hyavoid⟩ :=
      Metric.dense_iff.mp hd x (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨y, Metric.mem_ball.mp hyball, hyavoid⟩
  choose u hu using hnear
  refine ⟨u, hu, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hu n).1.le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- Adding a direction with nonzero residual pairing strictly improves squared
distance. The candidate adds the projection of the residual onto the new direction. -/
private theorem squared_infDist_lt_of_residual_pairing
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x u : H)
    (hpair : ⟪x - V.starProjection x, u⟫_ℝ ≠ 0) :
    Metric.infDist x (↑(V ⊔ Submodule.span ℝ {u}) : Set H) ^ 2 <
      Metric.infDist x (V : Set H) ^ 2 := by
  let p := V.starProjection x
  let a := ⟪x - p, u⟫_ℝ
  let c := a / ‖u‖ ^ 2
  have ha : a ≠ 0 := hpair
  have hunorm : 0 < ‖u‖ := by
    apply norm_pos_iff.mpr
    rintro rfl
    exact hpair (inner_zero_right _)
  have hdrop : 0 < a ^ 2 / ‖u‖ ^ 2 :=
    div_pos (sq_pos_of_ne_zero ha) (pow_pos hunorm 2)
  have hmem : p + c • u ∈ V ⊔ Submodule.span ℝ {u} :=
    Submodule.add_mem_sup (V.starProjection_apply_mem x)
      ((Submodule.span ℝ {u}).smul_mem c (Submodule.mem_span_singleton_self u))
  have hstep : dist x (p + c • u) ^ 2 = dist x p ^ 2 - a ^ 2 / ‖u‖ ^ 2 := by
    simp only [dist_eq_norm, sub_add_eq_sub_sub, norm_sub_sq_real (x - p) (c • u),
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    change ‖x - p‖ ^ 2 - 2 * (c * a) + c ^ 2 * ‖u‖ ^ 2 =
      ‖x - p‖ ^ 2 - a ^ 2 / ‖u‖ ^ 2
    dsimp only [c]
    field_simp [hunorm.ne']
    ring
  have hbound : Metric.infDist x (↑(V ⊔ Submodule.span ℝ {u}) : Set H) ≤
      dist x (p + c • u) :=
    Metric.infDist_le_dist_of_mem hmem
  calc
    Metric.infDist x (↑(V ⊔ Submodule.span ℝ {u}) : Set H) ^ 2
        ≤ dist x (p + c • u) ^ 2 :=
      (sq_le_sq₀ Metric.infDist_nonneg dist_nonneg).2 hbound
    _ = dist x p ^ 2 - a ^ 2 / ‖u‖ ^ 2 := hstep
    _ < dist x p ^ 2 := sub_lt_self _ hdrop
    _ = Metric.infDist x (V : Set H) ^ 2 := by
      change dist x (V.starProjection x) ^ 2 = _
      rw [V.dist_starProjection_eq_infDist x]

/-- For an orthogonal new direction, the pairing with the target equals the residual
pairing. This lets the strict decrease follow directly from avoiding the pairing kernel. -/
private theorem squared_infDist_lt_of_orthogonal_pairing
    (V : Submodule ℝ H) [V.HasOrthogonalProjection] (x u : H)
    (hu : u ∈ Vᗮ) (hpair : ⟪x, u⟫_ℝ ≠ 0) :
    Metric.infDist x (↑(V ⊔ Submodule.span ℝ {u}) : Set H) ^ 2 <
      Metric.infDist x (V : Set H) ^ 2 := by
  apply squared_infDist_lt_of_residual_pairing V x u
  have horth : ⟪V.starProjection x, u⟫_ℝ = 0 :=
    (V.mem_orthogonal u).mp hu _ (V.starProjection_apply_mem x)
  simpa only [inner_sub_left, horth, sub_zero] using hpair

end GenericApproximation

section ShellDirections

open MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct
open NymanBeurlingFiniteGramDistance (sourceVector synthesis synthesis_apply)

private abbrev unitInterval : Set ℝ := Ioo 0 1

private def restrictOutside :
    RealCarrier →L[ℝ] Lp ℝ 2 (positiveMeasure.restrict unitIntervalᶜ) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by simpa only [one_smul] using
      (Measure.restrict_le_self : positiveMeasure.restrict unitIntervalᶜ ≤ positiveMeasure))

/-- Real `L²(0,∞)` vectors vanishing almost everywhere outside `(0,1)`. -/
def supported : Submodule ℝ RealCarrier := restrictOutside.ker

private theorem supported_isClosed : IsClosed (supported : Set RealCarrier) :=
  restrictOutside.isClosed_ker

instance : CompleteSpace supported := supported_isClosed.isComplete.completeSpace_coe

theorem mem_supported_iff (f : RealCarrier) :
    f ∈ supported ↔ ∀ᵐ t ∂positiveMeasure, t ∉ Ioo (0 : ℝ) 1 → f t = 0 := by
  let μ := positiveMeasure.restrict unitIntervalᶜ
  have hcoe : (restrictOutside f : ℝ → ℝ) =ᵐ[μ] f :=
    Lp.coeFn_LpToLpOfMeasureLeSMul _ _ f
  change restrictOutside f = 0 ↔ ∀ᵐ t ∂positiveMeasure, t ∈ unitIntervalᶜ → f t = 0
  have hmeas : MeasurableSet unitIntervalᶜ := measurableSet_Ioo.compl
  rw [← ae_restrict_iff' hmeas]
  have hzero : ((0 : Lp ℝ 2 μ) : ℝ → ℝ) =ᵐ[μ] (0 : ℝ → ℝ) :=
    Lp.coeFn_zero ℝ 2 μ
  constructor
  · intro hf
    rw [hf] at hcoe
    exact hcoe.symm.trans hzero
  · intro hf
    have hfZero : (f : ℝ → ℝ) =ᵐ[μ] (0 : ℝ → ℝ) := hf
    exact Lp.ext (hcoe.trans (hfZero.trans hzero.symm))

private def truncate (f : RealCarrier) : RealCarrier :=
  ((Lp.memLp f).indicator measurableSet_Ioo.nullMeasurableSet).toLp
    (unitInterval.indicator (f : ℝ → ℝ))

private theorem truncate_coe_ae (f : RealCarrier) :
    (truncate f : ℝ → ℝ) =ᵐ[positiveMeasure] unitInterval.indicator (f : ℝ → ℝ) :=
  MemLp.coeFn_toLp _

private theorem truncate_mem_supported (f : RealCarrier) : truncate f ∈ supported := by
  apply (mem_supported_iff _).2
  filter_upwards [truncate_coe_ae f] with t ht hout
  exact ht.trans (Set.indicator_of_notMem hout _)

private theorem inner_truncate (f : RealCarrier) :
    ⟪truncate f, f⟫_ℝ = ⟪truncate f, truncate f⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [truncate_coe_ae f] with t ht
  by_cases hin : t ∈ unitInterval
  · rw [ht.trans (Set.indicator_of_mem hin _)]
  · simp only [ht.trans (Set.indicator_of_notMem hin _), inner_zero_left]

private abbrev generator (n : ℕ) : RealCarrier := fractionalReciprocal (n + 1) (by omega)

instance (n : ℕ) : FiniteDimensional ℝ (V n) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

instance (n : ℕ) : CompleteSpace (V n) := FiniteDimensional.complete ℝ (V n)

private theorem eq_zero_of_ae_zero_on_unit {n : ℕ} {f : RealCarrier} (hf : f ∈ V n)
    (hzero : ∀ᵐ t ∂(volume : Measure ℝ).restrict unitInterval, f t = 0) : f = 0 := by
  classical
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ (v := fun i : Fin n => generator i.val)).mp hf
  let index : Fin n ↪ ℕ := ⟨fun i => i.val + 1, fun _ _ h => Fin.ext (Nat.add_right_cancel h)⟩
  let s : Finset ℕ := Finset.univ.map index
  let coeff : ℕ → ℝ := Function.extend index c 0
  have hs (k : ℕ) (hk : k ∈ s) : 0 < k := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    exact Nat.zero_lt_succ i.val
  have hformula (t : ℝ) :
      combination s coeff t =
        ∑ i : Fin n, c i * fractionalReciprocalFn (i.val + 1) t := by
    unfold combination s
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    change coeff (index i) * fractionalReciprocalFn (i.val + 1) t =
      c i * fractionalReciprocalFn (i.val + 1) t
    rw [show coeff (index i) = c i from index.injective.extend_apply c 0 i]
  have hrep : (f : ℝ → ℝ) =ᵐ[positiveMeasure]
      combination s coeff := by
    have hterm : ∀ᵐ t ∂positiveMeasure, ∀ i : Fin n,
        (c i • generator i.val) t = c i * fractionalReciprocalFn (i.val + 1) t := by
      apply ae_all_iff.mpr
      intro i
      have hgen : (generator i.val : ℝ → ℝ) =ᵐ[positiveMeasure]
          fractionalReciprocalFn (i.val + 1) := MemLp.coeFn_toLp _
      filter_upwards [Lp.coeFn_smul (c i) (generator i.val), hgen] with t hsm ht
      simpa only [Pi.smul_apply, smul_eq_mul, ht] using hsm
    rw [← hc]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [hterm] with t ht
    simp only [hformula, ht]
  have hle : (volume : Measure ℝ).restrict unitInterval ≤ positiveMeasure :=
    Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  have hcomb : ∀ᵐ t ∂(volume : Measure ℝ).restrict unitInterval,
      combination s coeff t = 0 := by
    filter_upwards [ae_mono hle hrep, hzero] with t hrep_t hz
    exact hrep_t.symm.trans hz
  exact Lp.ext ((hrep.trans
    (combination_ae_zero_on_pos s coeff hs hcomb)).trans
    (Lp.coeFn_zero ℝ 2 positiveMeasure).symm)

/-- The next natural dilation lies outside the span of its predecessors. -/
theorem generator_not_mem (n : ℕ) :
    fractionalReciprocal (n + 1) (by omega) ∉ V n := by
  intro hn
  obtain ⟨c, hc⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℝ (v := fun i : Fin n => generator i.val)).mp hn
  let z : EuclideanSpace ℂ (Fin (n + 1)) :=
    WithLp.toLp 2 (Fin.snoc (fun i : Fin n => (c i : ℂ)) (-1 : ℂ))
  let complexify := Complex.ofRealCLM.compLpL 2 positiveMeasure
  have hsum : (∑ i : Fin n, (c i : ℂ) • sourceVector (i.val + 1) (by omega)) =
      sourceVector (n + 1) (by omega) := by
    have h := congrArg complexify hc
    change complexify (∑ i : Fin n, c i • generator i.val) = complexify (generator n) at h
    rw [map_sum] at h
    simp only [map_smul] at h
    refine Eq.trans ?_ h
    apply Finset.sum_congr rfl
    intro i _
    exact algebraMap_smul ℂ (c i) (sourceVector (i.val + 1) (by omega))
  have hz : synthesis (n + 1) z = 0 := by
    rw [synthesis_apply, Fin.sum_univ_castSucc]
    simp only [z, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc,
      Fin.val_last, hsum, neg_smul, one_smul, add_neg_cancel]
  have hz0 : z = 0 := NymanFiniteSynthesisInjective.synthesis_injective (n + 1)
    (hz.trans (map_zero (synthesis (n + 1))).symm)
  have hlast : z (Fin.last n) = (0 : ℂ) :=
    congrArg (fun w : EuclideanSpace ℂ (Fin (n + 1)) => w (Fin.last n)) hz0
  have hneg : (-1 : ℂ) = 0 := by
    simpa only [z, PiLp.toLp_apply, Fin.snoc_last] using hlast
  exact (neg_ne_zero.mpr one_ne_zero) hneg

/-- The new direction in `V (n + 1)` orthogonal to `V n`. -/
private def newDirection (n : ℕ) : RealCarrier := generator n - (V n).starProjection (generator n)

private theorem newDirection_mem (n : ℕ) : newDirection n ∈ V (n + 1) := by
  have hle : V n ≤ V (n + 1) := Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, rfl⟩)
  exact (V (n + 1)).sub_mem (Submodule.subset_span ⟨Fin.last n, rfl⟩)
    (hle ((V n).starProjection_apply_mem (generator n)))

private theorem newDirection_orthogonal (n : ℕ) : newDirection n ∈ (V n)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal (K := V n) (generator n)

private theorem newDirection_ne_zero (n : ℕ) : newDirection n ≠ 0 := by
  intro hz
  have heq : generator n = (V n).starProjection (generator n) := sub_eq_zero.mp hz
  apply generator_not_mem n
  change generator n ∈ V n
  rw [heq]
  exact (V n).starProjection_apply_mem (generator n)

/-- The pairing with the new orthogonal direction, restricted to the supported space. -/
private def shellPairing (n : ℕ) : supported →L[ℝ] ℝ :=
  (innerSL ℝ (newDirection n)).comp supported.subtypeL

private theorem shellPairing_apply (n : ℕ) (f : supported) :
    shellPairing n f = ⟪(f : RealCarrier), newDirection n⟫_ℝ :=
  real_inner_comm (f : RealCarrier) (newDirection n)

private theorem shellPairing_ne_zero (n : ℕ) : shellPairing n ≠ 0 := by
  let u := newDirection n
  let w : supported := ⟨truncate u, truncate_mem_supported u⟩
  have hw : truncate u ≠ 0 := by
    intro hz
    have hind := (truncate_coe_ae u).symm.trans (show (truncate u : ℝ → ℝ) =ᵐ[positiveMeasure] 0 by
      rw [hz]
      exact Lp.coeFn_zero ℝ 2 positiveMeasure)
    have hle : (volume : Measure ℝ).restrict unitInterval ≤ positiveMeasure :=
      Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
    have hu : ∀ᵐ t ∂(volume : Measure ℝ).restrict unitInterval, u t = 0 := by
      filter_upwards [ae_mono hle hind, ae_restrict_mem measurableSet_Ioo] with t ht hin
      simpa only [Set.indicator_of_mem hin, Pi.zero_apply] using ht
    exact newDirection_ne_zero n (eq_zero_of_ae_zero_on_unit (newDirection_mem n) hu)
  have hpos : 0 < shellPairing n w := by
    rw [shellPairing_apply]
    change 0 < ⟪truncate u, u⟫_ℝ
    rw [inner_truncate]
    exact real_inner_self_pos.mpr hw
  intro h
  exact hpos.ne' (congrArg (fun L : supported →L[ℝ] ℝ => L w) h)

end ShellDirections

section SupportedApproximation

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct

private abbrev upperInterval : Set ℝ := Ioo (3 / 4 : ℝ) 1

private def upperIndicator : RealCarrier :=
  indicatorConstLp 2 measurableSet_Ioo
    ((Measure.restrict_le_self (s := Ioi (0 : ℝ)) upperInterval).trans_lt
      measure_Ioo_lt_top).ne (1 : ℝ)

private theorem upperIndicator_coe_ae :
    (upperIndicator : ℝ → ℝ) =ᵐ[positiveMeasure] upperInterval.indicator (fun _ => 1) :=
  indicatorConstLp_coeFn

private theorem restrict_Ioo_le_positiveMeasure {a b : ℝ} (ha : 0 ≤ a) :
    (volume : Measure ℝ).restrict (Ioo a b) ≤ positiveMeasure :=
  Measure.restrict_mono (fun _ hx => ha.trans_lt hx.1) le_rfl

/-- The same indicator witnesses properness for every finite span. On `(1/2,1)`
each finite combination has the form `C / t - c`. Vanishing on the lower
subinterval forces both coefficients to vanish, whereas the indicator is one
on the upper subinterval. -/
private theorem supported_comap_V_ne_top (j : ℕ) : (V j).comap supported.subtype ≠ ⊤ := by
  classical
  have hw : upperIndicator ∈ supported := by
    apply (mem_supported_iff _).2
    filter_upwards [upperIndicator_coe_ae] with t ht hout
    exact ht.trans (indicator_of_notMem (fun hin => hout ⟨by linarith [hin.1], hin.2⟩) _)
  intro htop
  have hmem : upperIndicator ∈ V j := by
    have h : (⟨upperIndicator, hw⟩ : supported) ∈ (V j).comap supported.subtype := by
      rw [htop]
      exact Submodule.mem_top
    exact h
  let g (i : Fin j) : RealCarrier := fractionalReciprocal (i.val + 1) (by omega)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ (v := g)).mp hmem
  let index : Fin j ↪ ℕ := ⟨fun i => i.val + 1, fun _ _ h => Fin.ext (Nat.add_right_cancel h)⟩
  let s : Finset ℕ := Finset.univ.map index
  let coeff : ℕ → ℝ := Function.extend index c 0
  have hs (k : ℕ) (hk : k ∈ s) : 0 < k := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hk
    exact Nat.zero_lt_succ i.val
  have hrep : (upperIndicator : ℝ → ℝ) =ᵐ[positiveMeasure] combination s coeff := by
    have hterm : ∀ᵐ t ∂positiveMeasure, ∀ i : Fin j,
        (c i • g i) t = c i * fractionalReciprocalFn (i.val + 1) t := by
      apply ae_all_iff.mpr
      intro i
      have hgen : (g i : ℝ → ℝ) =ᵐ[positiveMeasure]
          fractionalReciprocalFn (i.val + 1) := MemLp.coeFn_toLp _
      filter_upwards [Lp.coeFn_smul (c i) (g i), hgen] with t hsm ht
      simpa only [Pi.smul_apply, smul_eq_mul, ht] using hsm
    rw [← hc]
    refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
    filter_upwards [hterm] with t ht
    simp only [ht, combination, s, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro i _
    change c i * fractionalReciprocalFn (i.val + 1) t =
      coeff (index i) * fractionalReciprocalFn (i.val + 1) t
    rw [show coeff (index i) = c i from index.injective.extend_apply c 0 i]
  let C := reciprocalSum s coeff
  let d := if 1 ∈ s then coeff 1 else 0
  have heq := hrep.symm.trans upperIndicator_coe_ae
  have hlower : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (1 / 2 : ℝ) (3 / 4)),
      C / t - d = 0 := by
    filter_upwards [ae_mono (restrict_Ioo_le_positiveMeasure (by norm_num : (0 : ℝ) ≤ 1 / 2)) heq,
      ae_restrict_mem measurableSet_Ioo] with t ht hin
    rw [← combination_on_half s coeff hs ⟨hin.1, by linarith [hin.2]⟩]
    exact ht.trans (indicator_of_notMem (fun hu => (hin.2.trans hu.1).false) _)
  obtain ⟨hC, hd⟩ := div_sub_eq_zero_ae_Ioo _ _ C d (by norm_num) (by norm_num) hlower
  have hupper : ∀ᵐ t ∂(volume : Measure ℝ).restrict upperInterval, C / t - d = 1 := by
    filter_upwards [ae_mono (restrict_Ioo_le_positiveMeasure (by norm_num : (0 : ℝ) ≤ 3 / 4)) heq,
      ae_restrict_mem measurableSet_Ioo] with t ht hin
    rw [← combination_on_half s coeff hs ⟨by linarith [hin.1], hin.2⟩]
    exact ht.trans (indicator_of_mem hin _)
  have hmeasure : (volume : Measure ℝ) upperInterval ≠ 0 := by
    exact (Real.volume_Ioo (a := (3 / 4 : ℝ)) (b := 1)).trans_ne
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  obtain ⟨t, _, ht⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hmeasure hupper
  simp [hC, hd] at ht

private theorem V_le_succ (j : ℕ) : V j ≤ V (j + 1) :=
  Submodule.span_mono (by
    rintro _ ⟨i, rfl⟩
    exact ⟨i.castSucc, rfl⟩)

private theorem V_isClosed (j : ℕ) : IsClosed (V j : Set RealCarrier) :=
  (V j).closed_of_finiteDimensional

/-- Supported approximants to the finite target, with positive squared distance
to every finite span and a strict decrease whenever the span grows by one. -/
private theorem exists_generic_shell_sequence :
    ∃ f : ℕ → supported,
      Tendsto (fun m => (f m : RealCarrier)) atTop (𝓝 q) ∧
      (∀ m, dist (f m : RealCarrier) q < 1 / ((m : ℝ) + 1)) ∧
      (∀ m j, shellPairing j (f m) ≠ 0) ∧
      ∀ m j, 0 < Metric.infDist (f m : RealCarrier) (V j : Set RealCarrier) ^ 2 ∧
        Metric.infDist (f m : RealCarrier) (V (j + 1) : Set RealCarrier) ^ 2 <
          Metric.infDist (f m : RealCarrier) (V j : Set RealCarrier) ^ 2 := by
  let target : supported := ⟨q, (mem_supported_iff q).2 q_supported⟩
  obtain ⟨f, hf, hlim⟩ :=
    exists_generic_target_sequence supported supported_isClosed V V_isClosed
      supported_comap_V_ne_top shellPairing shellPairing_ne_zero target
  refine ⟨f, hlim, fun m => (hf m).1, fun m j => (hf m).2.2 j, fun m j => ⟨?_, ?_⟩⟩
  · have hpos : 0 < Metric.infDist (f m : RealCarrier) (V j : Set RealCarrier) :=
      ((V_isClosed j).notMem_iff_infDist_pos ⟨0, (V j).zero_mem⟩).mp ((hf m).2.1 j)
    exact pow_pos hpos 2
  · let W := V j ⊔ Submodule.span ℝ {newDirection j}
    have hW : W ≤ V (j + 1) :=
      sup_le (V_le_succ j) (Submodule.span_le.mpr (singleton_subset_iff.mpr (newDirection_mem j)))
    have hdist := Metric.infDist_le_infDist_of_subset (x := (f m : RealCarrier))
      (show (W : Set RealCarrier) ⊆ V (j + 1) from hW) ⟨0, W.zero_mem⟩
    have hpair := (hf m).2.2 j
    rw [shellPairing_apply] at hpair
    exact ((sq_le_sq₀ Metric.infDist_nonneg Metric.infDist_nonneg).2 hdist).trans_lt
      (squared_infDist_lt_of_orthogonal_pairing (V j) (f m) (newDirection j)
        (newDirection_orthogonal j) hpair)

/-- The supported approximants used in the probability model. -/
def targets : ℕ → supported :=
  Classical.choose exists_generic_shell_sequence

theorem targets_tendsto : Tendsto (fun n => (targets n : RealCarrier)) atTop (𝓝 q) :=
  (Classical.choose_spec exists_generic_shell_sequence).1

theorem targets_squaredDistance (m j : ℕ) :
    0 < Metric.infDist (targets m : RealCarrier) (V j : Set RealCarrier) ^ 2 ∧
      Metric.infDist (targets m : RealCarrier) (V (j + 1) : Set RealCarrier) ^ 2 <
        Metric.infDist (targets m : RealCarrier) (V j : Set RealCarrier) ^ 2 :=
  (Classical.choose_spec exists_generic_shell_sequence).2.2.2 m j

end SupportedApproximation

end D5.S3.Observer.Hilbert.DarsesSupportedTargets
