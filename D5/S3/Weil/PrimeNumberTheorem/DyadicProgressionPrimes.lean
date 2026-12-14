/- GID: D5/S3/Weil/PrimeNumberTheorem/DyadicProgressionPrimes
   generality: G
   mirror-B: D5/B/S3/Weil/PrimeNumberTheorem/DyadicProgressionPrimes
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.NumberTheory.LSeries.PrimesInAP]
   utility: none
   digest: Every fixed reduced residue class eventually has two primes in each open dyadic interval. -/

import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
Omega original.
The pole-subtracted Dirichlet series and a Fourier minorant give two primes in every
sufficiently large open dyadic interval, for each fixed reduced residue class.
-/

namespace D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes

open Filter Set MeasureTheory Complex
open ArithmeticFunction.vonMangoldt
open scoped Topology FourierTransform SchwartzMap Convolution ComplexConjugate

noncomputable section

variable {M : ℕ}

private def dyadic (l : ℕ) : Finset ℕ := Finset.Ioo l (2 * l)

private def primeClass (a : ZMod M) (l : ℕ) : Finset ℕ :=
  (dyadic l).filter fun p => p.Prime ∧ (p : ZMod M) = a

@[simp] private theorem mem_primeClass {a : ZMod M} {l p : ℕ} :
    p ∈ primeClass a l ↔ l < p ∧ p < 2 * l ∧ p.Prime ∧ (p : ZMod M) = a := by
  simp [primeClass, dyadic, and_assoc]

private def weight (a : ZMod M) (n : ℕ) : ℝ := residueClass a n / n

private def nonprimeWeight (a : ZMod M) (n : ℕ) : ℝ := (if n.Prime then 0 else residueClass a n) / n

private def dyadicMass (a : ZMod M) (l : ℕ) : ℝ := ∑ n ∈ dyadic l, weight a n

private def primeMass (a : ZMod M) (l : ℕ) : ℝ := ∑ p ∈ primeClass a l, Real.log p / p

private theorem nonprimeWeight_nonneg (a : ZMod M) (n : ℕ) : 0 ≤ nonprimeWeight a n := by
  unfold nonprimeWeight
  positivity [residueClass_nonneg a n]

private theorem dyadicMass_sub_primeMass (a : ZMod M) (l : ℕ) :
    dyadicMass a l - primeMass a l = ∑ n ∈ dyadic l, nonprimeWeight a n := by
  classical
  unfold dyadicMass primeMass primeClass
  rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hp : n.Prime <;> by_cases ha : (n : ZMod M) = a <;>
    simp [weight, nonprimeWeight, residueClass, hp, ha,
      ArithmeticFunction.vonMangoldt_apply_prime]

private theorem tendsto_nonprimeMass (a : ZMod M) :
    Tendsto (fun l => ∑ n ∈ dyadic l, nonprimeWeight a n) atTop (𝓝 0) := by
  have hs : Summable (nonprimeWeight a) := summable_residueClass_non_primes_div a
  apply squeeze_zero (fun l => Finset.sum_nonneg fun n _ => nonprimeWeight_nonneg a n)
    (g := fun l => ∑' k, nonprimeWeight a (k + l)) _ (tendsto_sum_nat_add _)
  intro l
  have hsum : Summable (fun k => nonprimeWeight a (k + l)) :=
    hs.comp_injective (fun _ _ h => Nat.add_right_cancel h)
  calc
    _ = ∑ k ∈ (dyadic l).image (· - l), nonprimeWeight a (k + l) := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro n hn
        rw [Nat.sub_add_cancel ((Finset.mem_Ioo.mp hn).1.le)]
      · intro x hx y hy h
        have hx' := (Finset.mem_Ioo.mp hx).1
        have hy' := (Finset.mem_Ioo.mp hy).1
        change x - l = y - l at h
        omega
    _ ≤ _ := hsum.sum_le_tsum _ (fun k _ => nonprimeWeight_nonneg a (k + l))

private theorem eventually_primeMass_pos_lower_bound (a : ZMod M)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ l : ℕ in atTop, δ ≤ dyadicMass a l) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ l : ℕ in atTop, δ ≤ primeMass a l := by
  obtain ⟨δ, hδ, hmass⟩ := h
  refine ⟨δ / 2, by positivity, ?_⟩
  filter_upwards [hmass, (tendsto_nonprimeMass a).eventually_lt_const (show 0 < δ / 2 by positivity)]
    with l hL htail
  rw [← dyadicMass_sub_primeMass] at htail
  linarith

private theorem tendsto_single_prime_bound :
    Tendsto (fun l : ℕ => Real.log (2 * (l : ℝ)) / l) atTop (𝓝 0) := by
  have hscale : Tendsto (fun l : ℕ => 2 * (l : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).2 tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  convert ((hlog.comp hscale).const_mul 2) using 1
  · ext l
    dsimp only [Function.comp_apply]
    rw [← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  · simp

/-- A positive lower bound on dyadic von Mangoldt mass forces two distinct primes. -/
private theorem eventually_two_primes_of_mass (a : ZMod M)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ l : ℕ in atTop, δ ≤ dyadicMass a l) :
    ∀ᶠ l : ℕ in atTop, ∃ p q : ℕ,
      l < p ∧ p < 2 * l ∧ p.Prime ∧ (p : ZMod M) = a ∧
      l < q ∧ q < 2 * l ∧ q.Prime ∧ (q : ZMod M) = a ∧ p ≠ q := by
  obtain ⟨δ, hδ, hmass⟩ := eventually_primeMass_pos_lower_bound a h
  filter_upwards [hmass, tendsto_single_prime_bound.eventually_lt_const hδ,
    eventually_gt_atTop (0 : ℕ)] with l hL hbound hLpos
  have hL' : 0 < (l : ℝ) := by exact_mod_cast hLpos
  have hlog : 0 ≤ Real.log (2 * (l : ℝ)) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ l := by exact_mod_cast hLpos
    linarith)
  have hcard : 1 < (primeClass a l).card := by
    by_contra! hcard
    have hub : primeMass a l ≤ Real.log (2 * (l : ℝ)) / l := calc
      _ ≤ ∑ _ ∈ primeClass a l, Real.log (2 * (l : ℝ)) / l := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hLp, hpL, hp, _⟩ := mem_primeClass.mp hp
        have hLp' : (l : ℝ) ≤ p := by exact_mod_cast hLp.le
        have hpL' : (p : ℝ) ≤ 2 * l := by exact_mod_cast hpL.le
        exact div_le_div₀ hlog
          (Real.log_le_log (by exact_mod_cast hp.pos) hpL') hL' hLp'
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_of_le_one_left (div_nonneg hlog hL'.le) (by exact_mod_cast hcard)
    linarith
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hcard
  obtain ⟨hLp, hpL, hp, hpa⟩ := mem_primeClass.mp hp
  obtain ⟨hLq, hqL, hq, hqa⟩ := mem_primeClass.mp hq
  exact ⟨p, q, hLp, hpL, hp, hpa, hLq, hqL, hq, hqa, hpq⟩

/-- Frequency shift for Mathlib's Fourier convention, with kernel `exp(-2π i ξ y)`. -/
private def frequency (ξ : ℝ) : ℂ := (↑(2 * Real.pi * ξ) : ℂ) * Complex.I

private def vertical (ε ξ : ℝ) : ℂ := 1 + (ε : ℂ) - frequency ξ

@[simp] private theorem vertical_re (ε ξ : ℝ) : (vertical ε ξ).re = 1 + ε := by
  simp [vertical, frequency, Complex.mul_re]

private def coefficients (a : ZMod M) (n : ℕ) : ℂ := residueClass a n

private def poleResidue (M : ℕ) : ℝ := (M.totient : ℝ)⁻¹

private theorem series_boundary [NeZero M] {a : ZMod M} (ha : IsUnit a)
    {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    LSeries (coefficients a) (vertical ε ξ) =
      LFunctionResidueClassAux a (vertical ε ξ) +
        (poleResidue M : ℂ) / (vertical ε ξ - 1) := by
  have h := eqOn_LFunctionResidueClassAux ha (show 1 < (vertical ε ξ).re by simp [hε])
  dsimp only at h
  unfold coefficients
  simpa only [poleResidue, Complex.ofReal_inv, Complex.ofReal_natCast, add_comm] using
    sub_eq_iff_eq_add.mp h.symm

private def boundaryError [NeZero M] (a : ZMod M) (ψ : ℝ → ℂ) (ε y : ℝ) : ℂ :=
  𝓕 (fun ξ => ψ ξ * LFunctionResidueClassAux a (vertical ε ξ)) y

private theorem tendsto_boundaryError [NeZero M] (a : ZMod M) (ψ : ℝ → ℂ) :
    Tendsto (boundaryError a ψ 0) atTop (𝓝 0) :=
  (Real.zero_at_infty_fourier _).mono_left atTop_le_cocompact

private def timeKernel (ψ : ℝ → ℂ) (t : ℝ) : ℝ := (𝓕⁻ ψ t).re

private theorem timeKernel_le (ψ : ℝ → ℂ) (t : ℝ) :
    timeKernel ψ t ≤ ∫ ξ, ‖ψ ξ‖ := by
  unfold timeKernel
  rw [Real.fourierInv_eq_fourier_neg]
  exact (Complex.re_le_norm _).trans (Real.norm_fourier_le_integral_norm _ _)

private def dampedWeight (a : ZMod M) (ε : ℝ) (n : ℕ) : ℝ :=
  weight a n * Real.exp (-ε * Real.log n)

private theorem norm_residue_term (a : ZMod M) (ε ξ : ℝ) (n : ℕ) :
    ‖LSeries.term (coefficients a) (vertical ε ξ) n‖ = dampedWeight a ε n := by
  rw [LSeries.norm_term_eq, vertical_re]
  by_cases hn : n = 0
  · simp [hn, dampedWeight, weight]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  simp only [hn, ite_false, coefficients, Complex.norm_real,
    Real.norm_of_nonneg (residueClass_nonneg a n), dampedWeight, weight]
  rw [Real.rpow_add hn', Real.rpow_one, neg_mul, Real.exp_neg, mul_comm ε,
    ← Real.rpow_def_of_pos hn', div_mul_eq_div_div, div_eq_mul_inv]

private theorem summable_dampedWeight (a : ZMod M) {ε : ℝ} (hε : 0 < ε) :
    Summable (dampedWeight a ε) := by
  have h : LSeriesSummable (coefficients a) (vertical ε 0) := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    refine (abscissaOfAbsConv_residueClass_le_one a).trans_lt ?_
    rw [vertical_re, ← EReal.coe_one, EReal.coe_lt_coe_iff]
    linarith
  exact h.norm.congr (norm_residue_term a ε 0)

private theorem dampedWeight_nonneg (a : ZMod M) (ε : ℝ) (n : ℕ) :
    0 ≤ dampedWeight a ε n := by
  unfold dampedWeight weight
  positivity [residueClass_nonneg a n]

private theorem dampedWeight_le (a : ZMod M) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    dampedWeight a ε n ≤ weight a n := by
  apply mul_le_of_le_one_right
  · unfold weight
    positivity [residueClass_nonneg a n]
  · exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (Real.log_natCast_nonneg n))

private theorem log_shift_mem {l n : ℕ} (hl : 0 < l) (hn : 0 < n) :
    Real.log n - Real.log l ∈ Ioo 0 (Real.log 2) ↔ n ∈ dyadic l := by
  have hl' : 0 < (l : ℝ) := by exact_mod_cast hl
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h2 : 0 < (2 : ℝ) * l := by positivity
  simp only [dyadic, Finset.mem_Ioo, mem_Ioo, sub_pos, sub_lt_iff_lt_add,
    ← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hl'.ne',
    Real.log_lt_log_iff hl' hn', Real.log_lt_log_iff hn' h2]
  norm_cast

/-- Positivity of the coefficients bounds the damped convolution by the undamped window mass. -/
private theorem damped_convolution_le (a : ZMod M) {ψ : ℝ → ℂ}
    (hsign : ∀ t ∉ Ioo 0 (Real.log 2), timeKernel ψ t ≤ 0)
    {ε : ℝ} (hε : 0 < ε) {l : ℕ} (hl : 0 < l) :
    (∑' n, dampedWeight a ε n * timeKernel ψ (Real.log n - Real.log l)) ≤
      (∫ ξ, ‖ψ ξ‖) * dyadicMass a l := by
  classical
  let C : ℝ := ∫ ξ, ‖ψ ξ‖
  have hC : 0 ≤ C := integral_nonneg (fun _ => norm_nonneg _)
  have hsum : Summable fun n => dampedWeight a ε n * timeKernel ψ (Real.log n - Real.log l) := by
    apply Summable.of_norm_bounded (g := fun n => C * dampedWeight a ε n)
      ((summable_dampedWeight a hε).mul_left C)
    intro n
    rw [norm_mul, Real.norm_of_nonneg (dampedWeight_nonneg a ε n), mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (dampedWeight_nonneg a ε n)
    unfold timeKernel C
    rw [Real.fourierInv_eq_fourier_neg]
    exact (Complex.abs_re_le_norm _).trans (Real.norm_fourier_le_integral_norm _ _)
  have hfinite : Summable ((↑(dyadic l) : Set ℕ).indicator (fun n => C * weight a n)) :=
    summable_of_ne_finset_zero (s := dyadic l) fun n hn => Set.indicator_of_notMem hn _
  calc
    _ ≤ ∑' n, ((↑(dyadic l) : Set ℕ).indicator (fun n => C * weight a n)) n := by
      apply hsum.tsum_le_tsum _ hfinite
      intro n
      by_cases hn : n ∈ dyadic l
      · rw [Set.indicator_of_mem hn]
        calc
          _ ≤ dampedWeight a ε n * C :=
            mul_le_mul_of_nonneg_left (timeKernel_le ψ _) (dampedWeight_nonneg a ε n)
          _ ≤ _ := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (dampedWeight_le a hε.le n) hC
      · rw [Set.indicator_of_notMem (by exact hn)]
        rcases Nat.eq_zero_or_pos n with rfl | hnpos
        · simp [dampedWeight, weight]
        · apply mul_nonpos_of_nonneg_of_nonpos (dampedWeight_nonneg a ε n)
          exact hsign _ ((log_shift_mem hl hnpos).not.mpr hn)
    _ = _ := by
      rw [tsum_eq_sum (s := dyadic l) (fun n hn => Set.indicator_of_notMem hn _),
        dyadicMass, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun n hn => Set.indicator_of_mem hn _)

private theorem tendsto_boundaryError_right [NeZero M] (a : ZMod M) (y : ℝ)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun ε => boundaryError a ψ ε y) (𝓝[≥] 0) (𝓝 (boundaryError a ψ 0 y)) := by
  let F (ε ξ : ℝ) :=
    Complex.exp (↑(-2 * Real.pi * ξ * y) * Complex.I) *
      (ψ ξ * LFunctionResidueClassAux a (vertical (max ε 0) ξ))
  have hg : Continuous (fun z : ℝ × ℝ => LFunctionResidueClassAux a
      (vertical (max z.1 0) z.2)) := by
    apply (continuousOn_LFunctionResidueClassAux a).comp_continuous
    · unfold vertical frequency
      fun_prop
    · intro z
      change 1 ≤ (vertical (max z.1 0) z.2).re
      rw [vertical_re]
      linarith [le_max_right z.1 (0 : ℝ)]
  have hF : Continuous (Function.uncurry F) := by
    change Continuous (fun z : ℝ × ℝ => _)
    exact (by fun_prop : Continuous (fun z : ℝ × ℝ =>
      Complex.exp (↑(-2 * Real.pi * z.2 * y) * Complex.I))).mul
        ((hψ.comp continuous_snd).mul hg)
  have hi := continuous_parametric_integral_of_continuous (μ := volume) hF hc.isCompact
  have heq (ε : ℝ) (hε : 0 ≤ ε) :
      (∫ ξ in tsupport ψ, F ε ξ) = boundaryError a ψ ε y := by
    rw [boundaryError, Real.fourier_real_eq_integral_exp_smul]
    have hs : MeasurableSet (tsupport ψ) := isClosed_closure.measurableSet
    rw [← integral_indicator (f := F ε) hs]
    apply integral_congr_ae
    filter_upwards with ξ
    by_cases hξ : ξ ∈ tsupport ψ
    · simp [hξ, F, max_eq_left hε, smul_eq_mul]
    · simp [hξ, image_eq_zero_of_notMem_tsupport hξ, smul_eq_mul]
  rw [← heq 0 le_rfl]
  refine (hi.continuousAt.continuousWithinAt (s := Ici (0 : ℝ))).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using heq ε hε

private def dampedPole (ψ : ℝ → ℂ) (ε y : ℝ) : ℝ :=
  ∫ t in Ioi (-y), Real.exp (-ε * (t + y)) * timeKernel ψ t

private theorem tendsto_dampedPole_right {ψ : ℝ → ℂ} (hf : Integrable (timeKernel ψ))
    (y : ℝ) :
    Tendsto (fun ε => dampedPole ψ ε y) (𝓝[≥] 0) (𝓝 (∫ t in Ioi (-y), timeKernel ψ t)) := by
  apply tendsto_integral_filter_of_dominated_convergence (bound := fun t => ‖timeKernel ψ t‖)
  · exact Eventually.of_forall (fun ε => (by fun_prop :
      Continuous (fun t : ℝ => Real.exp (-ε * (t + y)))).aestronglyMeasurable.mul
        hf.aestronglyMeasurable.restrict)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (by linarith [mem_Ioi.mp ht])))
  · exact hf.norm.restrict
  · filter_upwards with t
    have h : ContinuousAt (fun ε : ℝ => Real.exp (-ε * (t + y)) * timeKernel ψ t) 0 := by fun_prop
    simpa using h.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[≥] (0 : ℝ) ≤ 𝓝 0)

private theorem tendsto_pole_mass {ψ : ℝ → ℂ} (hf : Integrable (timeKernel ψ)) :
    Tendsto (fun y : ℝ => ∫ t in Ioi (-y), timeKernel ψ t) atTop
      (𝓝 (∫ t, timeKernel ψ t)) := by
  have hcover : (⋃ y : ℝ, Ioi (-y)) = univ := by
    apply eq_univ_of_forall
    intro t
    exact mem_iUnion.mpr ⟨1 - t, by simp only [mem_Ioi]; linarith⟩
  have hmono : Monotone (fun y : ℝ => Ioi (-y)) := fun _ _ h => Ioi_subset_Ioi (neg_le_neg h)
  simpa only [hcover, Measure.restrict_univ] using
    tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioi) hmono hf.integrableOn

/-- A compact-frequency minorant of the open unit window on the logarithmic scale. -/
private structure DyadicMinorant (ψ : ℝ → ℂ) : Prop where
  continuous : Continuous ψ
  compact : HasCompactSupport ψ
  integrable_timeKernel : Integrable (timeKernel ψ)
  positive_integral : 0 < ∫ t, timeKernel ψ t
  nonpos_outside : ∀ t ∉ Ioo 0 (Real.log 2), timeKernel ψ t ≤ 0

/-- Damped Fourier inversion for the residue-class series, split into its pole and remainder. -/
private def DampedIdentity [NeZero M] (a : ZMod M) (ψ : ℝ → ℂ) : Prop :=
  ∀ ε > 0, ∀ y : ℝ,
    (∑' n, dampedWeight a ε n * timeKernel ψ (Real.log n - y)) =
      (boundaryError a ψ ε y).re + poleResidue M * dampedPole ψ ε y

/-- Given the damped inversion identity, remove the damping and apply Riemann–Lebesgue. -/
private theorem eventually_mass_of_damped_identity [NeZero M] (a : ZMod M) {ψ : ℝ → ℂ}
    (hψ : DyadicMinorant ψ) (hid : DampedIdentity a ψ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ l : ℕ in atTop, δ ≤ dyadicMass a l := by
  let K : ℝ := poleResidue M * ∫ t, timeKernel ψ t
  have hK : 0 < K := mul_pos
    (inv_pos.mpr (by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos M))) hψ.positive_integral
  let C : ℝ := ∫ ξ, ‖ψ ξ‖
  have hC : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog : Tendsto (fun l : ℕ => Real.log l) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy : Tendsto (fun y => (boundaryError a ψ 0 y).re +
      poleResidue M * ∫ t in Ioi (-y), timeKernel ψ t) atTop (𝓝 K) := by
    simpa only [K, Function.comp_apply, Complex.zero_re, zero_add] using
      (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_boundaryError a ψ)).add
        ((tendsto_pole_mass hψ.integrable_timeKernel).const_mul (poleResidue M))
  refine ⟨K / 2 / max C 1, by positivity, ?_⟩
  filter_upwards [(hy.comp hlog).eventually_const_lt (show K / 2 < K by linarith),
    eventually_gt_atTop (0 : ℕ)] with l hhalf hl
  have hub : (boundaryError a ψ 0 (Real.log l)).re +
      poleResidue M * (∫ t in Ioi (-Real.log l), timeKernel ψ t) ≤ C * dyadicMass a l := by
    have hlim := (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_boundaryError_right a (Real.log l) hψ.continuous hψ.compact)).add
      ((tendsto_dampedPole_right hψ.integrable_timeKernel (Real.log l)).const_mul (poleResidue M))
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[≥] 0 := nhdsWithin_mono _ Ioi_subset_Ici_self
    apply le_of_tendsto (hlim.mono_left hle)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    dsimp only [Function.comp_apply]
    rw [← hid ε hε (Real.log l)]
    exact damped_convolution_le a hψ.nonpos_outside hε hl
  apply (div_le_iff₀ hC).mpr
  have hmass : 0 ≤ dyadicMass a l := by
    unfold dyadicMass
    exact Finset.sum_nonneg fun n _ => div_nonneg (residueClass_nonneg a n) (Nat.cast_nonneg n)
  exact hhalf.le.trans (hub.trans (by nlinarith [mul_le_mul_of_nonneg_right (le_max_left C 1) hmass]))

private def wave (ξ t : ℝ) : ℂ := Complex.exp (frequency ξ * (t : ℂ))

private theorem wave_norm (ξ t : ℝ) : ‖wave ξ t‖ = 1 := by
  simp [wave, frequency, Complex.norm_exp, Complex.mul_re, Complex.mul_im]

private theorem continuous_wave (t : ℝ) : Continuous (fun ξ => wave ξ t) := by
  unfold wave frequency
  fun_prop

private theorem fourier_wave (ψ : ℝ → ℂ) (t : ℝ) :
    𝓕 ψ t = ∫ ξ, wave ξ (-t) * ψ ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  ext ξ
  rw [smul_eq_mul]
  congr 2
  simp only [frequency, Complex.ofReal_neg, Complex.ofReal_mul]
  ring

private theorem inverse_wave (ψ : ℝ → ℂ) (t : ℝ) :
    𝓕⁻ ψ t = ∫ ξ, wave ξ t * ψ ξ := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_wave, neg_neg]

private theorem residue_term (a : ZMod M) (ε ξ : ℝ) (n : ℕ) :
    LSeries.term (coefficients a) (vertical ε ξ) n =
      (dampedWeight a ε n : ℂ) * wave ξ (Real.log n) := by
  by_cases hn : n = 0
  · simp [hn, LSeries.term, dampedWeight, weight]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hlog : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    exact (Complex.ofReal_log (Nat.cast_nonneg n)).symm
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hnC, hlog]
  unfold dampedWeight weight wave
  simp only [coefficients, vertical, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp,
    Complex.ofReal_neg, Complex.ofReal_natCast]
  rw [show (Real.log (n : ℝ) : ℂ) * (1 + (ε : ℂ) - frequency ξ) =
      (Real.log (n : ℝ) : ℂ) - (-(ε : ℂ) * ↑(Real.log n) + frequency ξ * ↑(Real.log n)) by ring,
    Complex.exp_sub, Complex.exp_add, ← hlog, Complex.exp_log hnC]
  rw [div_div_eq_mul_div]
  simp only [div_eq_mul_inv]
  ring

private theorem integrable_wave_mul {ψ : ℝ → ℂ} (hψ : Integrable ψ) (t : ℝ) :
    Integrable (fun ξ => wave ξ t * ψ ξ) := by
  refine hψ.norm.mono' ((continuous_wave t).aestronglyMeasurable.mul hψ.aestronglyMeasurable) ?_
  exact Eventually.of_forall (fun ξ => by simp [wave_norm])

private theorem convolution_series (a : ZMod M) {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    (∑' n, dampedWeight a ε n * timeKernel ψ (Real.log n - y)) =
      (𝓕 (fun ξ => ψ ξ * LSeries (coefficients a) (vertical ε ξ)) y).re := by
  let F (n : ℕ) (ξ : ℝ) :=
    (dampedWeight a ε n : ℂ) * (wave ξ (Real.log n - y) * ψ ξ)
  have hF (n : ℕ) : Integrable (F n) := (integrable_wave_mul hψ _).const_mul _
  have hν n : ∫ ξ, ‖F n ξ‖ = dampedWeight a ε n * ∫ ξ, ‖ψ ξ‖ := by
    simp [F, wave_norm, Real.norm_of_nonneg (dampedWeight_nonneg a ε n), integral_const_mul]
  have hs : Summable (fun n => ∫ ξ, ‖F n ξ‖) :=
    ((summable_dampedWeight a hε).mul_right _).congr (fun n => (hν n).symm)
  have hs' : Summable (fun n => ∫ ξ, F n ξ) :=
    Summable.of_norm_bounded hs (fun n => norm_integral_le_integral_norm _)
  have hreal n : (∫ ξ, F n ξ).re = dampedWeight a ε n * timeKernel ψ (Real.log n - y) := by
    simp only [F, integral_const_mul, Complex.re_ofReal_mul, timeKernel, inverse_wave]
  simp_rw [← hreal]
  rw [← Complex.re_tsum hs', integral_tsum_of_summable_integral_norm hF hs, fourier_wave]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  have hw (t : ℝ) : wave ξ (t - y) = wave ξ (-y) * wave ξ t := by
    unfold wave
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [LSeries, F, hw, residue_term]
  rw [← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr (fun _ => by ring)

private theorem pole_wave {ε : ℝ} (hε : 0 < ε) (y ξ : ℝ) :
    (∫ t in Ioi (-y), (Real.exp (-ε * (t + y)) : ℂ) * wave ξ t) =
      wave ξ (-y) / (vertical ε ξ - 1) := by
  let b : ℂ := frequency ξ - ε
  have hb : b.re < 0 := by simpa [b, frequency, Complex.mul_re] using neg_neg_of_pos hε
  have heq (t : ℝ) : (Real.exp (-ε * (t + y)) : ℂ) * wave ξ t =
      Complex.exp (-(ε : ℂ) * y) * Complex.exp (b * (t : ℂ)) := by
    simp only [wave, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_neg, ← Complex.exp_add]
    congr 1
    unfold b
    ring
  simp_rw [heq, integral_const_mul, integral_exp_mul_complex_Ioi hb]
  simp only [div_eq_mul_inv, mul_neg, ← mul_assoc, ← Complex.exp_add]
  rw [show -(ε : ℂ) * y + b * (-y : ℝ) = frequency ξ * (-y : ℝ) by
    push_cast
    unfold b
    ring]
  rw [show vertical ε ξ - 1 = -b by unfold vertical b; ring, inv_neg]
  unfold wave
  ring

private theorem fourier_pole {ψ : ℝ → ℂ} (hψ : Integrable ψ)
    {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    (𝓕 (fun ξ => ψ ξ / (vertical ε ξ - 1)) y).re = dampedPole ψ ε y := by
  let d (t : ℝ) := Real.exp (-ε * (t + y))
  have hd : IntegrableOn d (Ioi (-y)) := by
    have h := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hε) (-y)).const_mul
      (Real.exp (-ε * y))
    have heq : d = fun t => Real.exp (-ε * y) * Real.exp (-ε * t) := by
      ext t
      simp only [d, ← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact h
  let F (ξ t : ℝ) := (d t : ℂ) * (wave ξ t * ψ ξ)
  have hFi : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (-y)))) := by
    have hprod := hψ.norm.mul_prod hd
    refine hprod.mono' ?_ ?_
    · have hcont : Continuous (fun z : ℝ × ℝ => (d z.2 : ℂ) * wave z.1 z.2) := by
        unfold d wave frequency
        fun_prop
      have hp : AEStronglyMeasurable
          (fun z : ℝ × ℝ => ψ z.1) (volume.prod (volume.restrict (Ioi (-y)))) :=
        hψ.aestronglyMeasurable.comp_fst
      change AEStronglyMeasurable (fun z : ℝ × ℝ => (d z.2 : ℂ) * (wave z.1 z.2 * ψ z.1)) _
      simp_rw [← mul_assoc]
      exact hcont.aestronglyMeasurable.mul hp
    · filter_upwards with z
      change ‖(d z.2 : ℂ) * (wave z.1 z.2 * ψ z.1)‖ ≤ ‖ψ z.1‖ * d z.2
      have hd' : 0 ≤ d z.2 := (Real.exp_pos _).le
      simp only [norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_of_nonneg hd']
      exact le_of_eq (mul_comm _ _)
  have hξ (ξ : ℝ) :
      (∫ t in Ioi (-y), F ξ t) = wave ξ (-y) * (ψ ξ / (vertical ε ξ - 1)) := by
    simp only [F, ← mul_assoc, integral_mul_const, d, pole_wave hε]
    simp only [div_eq_mul_inv]
    ring
  have ht (t : ℝ) :
      (∫ ξ, F ξ t).re = d t * timeKernel ψ t := by
    simp only [F, integral_const_mul, Complex.re_ofReal_mul, timeKernel, inverse_wave]
  calc
    _ = (∫ ξ, ∫ t in Ioi (-y), F ξ t).re := by simp_rw [fourier_wave, hξ]
    _ = (∫ t in Ioi (-y), ∫ ξ, F ξ t).re := congrArg Complex.re (integral_integral_swap hFi)
    _ = _ := by
      have hi : Integrable (fun t => ∫ ξ, F ξ t) (volume.restrict (Ioi (-y))) :=
        hFi.integral_prod_right
      rw [← RCLike.re_eq_complex_re, ← integral_re hi]
      simp only [RCLike.re_eq_complex_re, ht, dampedPole, d]

private theorem damped_identity_of_continuous_compact [NeZero M] {a : ZMod M} (ha : IsUnit a)
    {ψ : ℝ → ℂ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ) : DampedIdentity a ψ := by
  intro ε hε y
  have hi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have haux : Continuous (fun ξ => LFunctionResidueClassAux a (vertical ε ξ)) := by
    apply (continuousOn_LFunctionResidueClassAux a).comp_continuous
    · unfold vertical frequency
      fun_prop
    · intro ξ
      change 1 ≤ (vertical ε ξ).re
      simp [hε.le]
  have hdenom (ξ : ℝ) : vertical ε ξ - 1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [Complex.sub_re, hε.ne'] at hr
  have hpole : Continuous (fun ξ => (vertical ε ξ - 1)⁻¹) := by
    apply Continuous.inv₀ _ hdenom
    unfold vertical frequency
    fun_prop
  have hi₁ : Integrable (fun ξ => ψ ξ * LFunctionResidueClassAux a (vertical ε ξ)) :=
    (hψ.mul haux).integrable_of_hasCompactSupport hc.mul_right
  have hi₂ : Integrable (fun ξ => ψ ξ / (vertical ε ξ - 1)) := by
    simp only [div_eq_mul_inv]
    exact (hψ.mul hpole).integrable_of_hasCompactSupport hc.mul_right
  have hsplit : (fun ξ => ψ ξ * LSeries (coefficients a) (vertical ε ξ)) =
      (fun ξ => ψ ξ * LFunctionResidueClassAux a (vertical ε ξ)) +
      ((poleResidue M : ℂ) • (fun ξ => ψ ξ / (vertical ε ξ - 1))) := by
    ext ξ
    simp only [series_boundary ha hε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp only [div_eq_mul_inv]
    ring
  rw [convolution_series a hi hε, hsplit, boundaryError]
  have hp := fourier_pole hi hε y
  rw [fourier_wave] at hp
  simp only [fourier_wave, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add]
  have heq (ξ : ℝ) : wave ξ (-y) * ((poleResidue M : ℂ) * (ψ ξ / (vertical ε ξ - 1))) =
      (poleResidue M : ℂ) * (wave ξ (-y) * (ψ ξ / (vertical ε ξ - 1))) := by ring
  simp_rw [heq]
  rw [integral_add (integrable_wave_mul hi₁ _) ((integrable_wave_mul hi₂ _).const_mul _),
    integral_const_mul, Complex.add_re, Complex.re_ofReal_mul, hp]

/-- The sole analytic input still needed is a real minorant with compact frequency support. -/
private def HasDyadicMinorant : Prop := ∃ ψ : ℝ → ℂ, DyadicMinorant ψ

/-- The conditional Stage A result for each fixed positive modulus and reduced class. -/
private theorem eventually_two_primes [NeZero M] {a : ZMod M} (ha : IsUnit a)
    (hminorant : HasDyadicMinorant) :
    ∀ᶠ l : ℕ in atTop, ∃ p q : ℕ,
      l < p ∧ p < 2 * l ∧ p.Prime ∧ (p : ZMod M) = a ∧
      l < q ∧ q < 2 * l ∧ q.Prime ∧ (q : ZMod M) = a ∧ p ≠ q := by
  obtain ⟨ψ, hψ⟩ := hminorant
  exact eventually_two_primes_of_mass a (eventually_mass_of_damped_identity a hψ
    (damped_identity_of_continuous_compact ha hψ.continuous hψ.compact))

private def bump : ContDiffBump (0 : ℝ) := default

private def bumpComplex : ℝ → ℂ := fun x => (bump x : ℂ)

private theorem bump_support : HasCompactSupport bumpComplex :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

private def b : 𝓢(ℝ, ℂ) :=
  bump_support.toSchwartzMap (Complex.ofRealCLM.contDiff.comp bump.contDiff)

private def correlation : 𝓢(ℝ, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) b b

private theorem b_zero : bump (0 : ℝ) = 1 :=
  bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)

private theorem correlation_support : HasCompactSupport (correlation : ℝ → ℂ) := by
  have heq : (correlation : ℝ → ℂ) =
      (b : ℝ → ℂ) ⋆[ContinuousLinearMap.mul ℂ ℂ] (b : ℝ → ℂ) := by
    funext x
    exact SchwartzMap.convolution_apply _ _ _ x
  rw [heq]
  exact bump_support.convolution _ bump_support

private theorem correlation_zero_pos : 0 < (correlation 0).re := by
  rw [correlation, SchwartzMap.convolution_apply]
  change 0 < (∫ x : ℝ, (bump x : ℂ) * (bump (0 - x) : ℂ)).re
  simp only [zero_sub, bump.neg, ← Complex.ofReal_mul]
  have hi : Integrable (fun x : ℝ => bump x * bump x) :=
    ((bump.contDiff (n := 0)).continuous.mul (bump.contDiff (n := 0)).continuous).integrable_of_hasCompactSupport
      bump.hasCompactSupport.mul_right
  rw [show (∫ x : ℝ, (↑(bump x * bump x) : ℂ)) =
      (↑(∫ x : ℝ, bump x * bump x) : ℂ) from Complex.ofRealCLM.integral_comp_comm hi,
    Complex.ofReal_re]
  exact integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ))
    ((bump.contDiff (n := 0)).continuous.mul (bump.contDiff (n := 0)).continuous) hi
    (fun x => mul_nonneg (bump.nonneg' x) (bump.nonneg' x)) (by simp [b_zero])

private theorem fourier_b_real (t : ℝ) : conj (𝓕 (b : ℝ → ℂ) t) = 𝓕 (b : ℝ → ℂ) t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  let F (x : ℝ) := exp (↑(-2 * Real.pi * x * t) * I) * b x
  have hi : Integrable F :=
    ((by fun_prop : Continuous (fun x : ℝ => exp (↑(-2 * Real.pi * x * t) * I))).mul
      b.continuous).integrable_of_hasCompactSupport bump_support.mul_left
  change conj (∫ x, F x) = ∫ x, F x
  rw [← show (∫ x, conj (F x)) = conj (∫ x, F x) from
    Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hi,
    ← integral_neg_eq_self F volume]
  apply integral_congr_ae
  filter_upwards with x
  change conj (exp (↑(-2 * Real.pi * x * t) * I) * (bump x : ℂ)) =
    exp (↑(-2 * Real.pi * (-x) * t) * I) * (bump (-x) : ℂ)
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    bump.neg]
  congr 2
  · push_cast
    ring
  · exact Complex.conj_ofReal _

private theorem correlation_inverse_nonneg (t : ℝ) :
    0 ≤ (𝓕⁻ (correlation : ℝ → ℂ) t).re := by
  rw [Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe, correlation,
    SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change 0 ≤ ((𝓕 b (-t)) * (𝓕 b (-t))).re
  rw [SchwartzMap.fourier_coe]
  have h := Complex.conj_eq_iff_re.mp (fourier_b_real (-t))
  rw [← h, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_self_nonneg _

private def scale (k : ℝ) (hk : k ≠ 0) (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := ℝ) (Units.mk0 k hk)) f

private theorem scale_apply (k : ℝ) (hk : k ≠ 0) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    scale k hk f x = f (k * x) := rfl

private theorem scale_compact {f : 𝓢(ℝ, ℂ)} (hf : HasCompactSupport (f : ℝ → ℂ))
    {k : ℝ} (hk : k ≠ 0) : HasCompactSupport (scale k hk f : ℝ → ℂ) :=
  hf.comp_homeomorph (Homeomorph.mulLeft₀ k hk)

private theorem inverse_scale (k : ℝ) (hk : 0 < k) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    𝓕⁻ (scale k hk.ne' f : ℝ → ℂ) t =
      (k⁻¹ : ℝ) • 𝓕⁻ (f : ℝ → ℂ) (t / k) := by
  simp_rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  rw [← show (∫ x : ℝ, (fun z : ℝ => exp (↑(-2 * Real.pi * z * -(t / k)) * I) • f z)
       (k * x)) = k⁻¹ • ∫ z : ℝ, exp (↑(-2 * Real.pi * z * -(t / k)) * I) • f z by
    simpa only [abs_of_pos (inv_pos.mpr hk)] using
      Measure.integral_comp_mul_left
        (fun z : ℝ => exp (↑(-2 * Real.pi * z * -(t / k)) * I) • f z) k]
  apply integral_congr_ae
  filter_upwards with x
  rw [scale_apply]
  congr 2
  push_cast
  congr 1
  field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne']

private abbrev D := SchwartzMap.derivCLM ℂ ℂ

private theorem inverse_second_derivative (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    𝓕⁻ (D (D f) : ℝ → ℂ) t =
      (-(2 * Real.pi)^2 * t^2 : ℝ) • 𝓕⁻ (f : ℝ → ℂ) t := by
  simp_rw [Real.fourierInv_eq_fourier_neg]
  have h (g : 𝓢(ℝ, ℂ)) : 𝓕 (D g : ℝ → ℂ) = fun x =>
      (2 * Real.pi * I * (x : ℝ)) * 𝓕 (g : ℝ → ℂ) x :=
    Real.fourier_deriv g.integrable g.differentiable (D g).integrable
  change 𝓕 (D (D f) : ℝ → ℂ) (-t) =
    (-(2 * Real.pi)^2 * t^2 : ℝ) • 𝓕 (f : ℝ → ℂ) (-t)
  rw [h (D f), h f, Complex.real_smul]
  push_cast
  simp only [pow_two]
  rw [← mul_assoc]
  rw [show (2 * (Real.pi : ℂ) * I * -↑t) * (2 * (Real.pi : ℂ) * I * -↑t) =
    -(2 * (Real.pi : ℂ) * (2 * (Real.pi : ℂ))) * (↑t * ↑t) by
      linear_combination (2 * (Real.pi : ℂ) * ↑t)^2 * Complex.I_sq]

private theorem shifted_kernel (ψ : ℝ → ℂ) (a t : ℝ) :
    timeKernel (fun x => exp (-(frequency x * a)) * ψ x) t = timeKernel ψ (t - a) := by
  unfold timeKernel
  simp_rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul, ← mul_assoc, ← exp_add]
  congr 2
  unfold frequency
  push_cast
  ring

private theorem integral_kernel (f : 𝓢(ℝ, ℂ)) :
    ∫ t, timeKernel (f : ℝ → ℂ) t = (f 0).re := by
  have heq : 𝓕 ((𝓕⁻ (f : ℝ → ℂ))) 0 = f 0 := by
    rw [← SchwartzMap.fourierInv_coe, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_fourierInv_eq]
  rw [Real.fourier_real_eq_integral_exp_smul] at heq
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at heq
  rw [← heq, ← RCLike.re_eq_complex_re, ← integral_re]
  · rfl
  · rw [← SchwartzMap.fourierInv_coe]
    exact (𝓕⁻ f).integrable

set_option maxHeartbeats 600000 in
private theorem hasDyadicMinorant : HasDyadicMinorant := by
  let a := Real.log 2 / 2
  have ha : 0 < a := half_pos (Real.log_pos (by norm_num))
  let c := ((2 * Real.pi)^2)⁻¹
  have hp : 0 < (2 * Real.pi)^2 := by positivity [Real.pi_pos]
  let A (k : ℝ) : ℝ := a^2 * (correlation 0).re + (c * k^2) * (D (D correlation) 0).re
  have hA0 : 0 < A 0 := by
    simpa [A] using mul_pos (pow_pos ha 2) correlation_zero_pos
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hNear : ∀ᶠ k : ℝ in 𝓝[>] 0, 0 < A k :=
    (hA.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt hA0
  obtain ⟨k, hAk, hk⟩ := (hNear.and self_mem_nhdsWithin).exists
  change 0 < k at hk
  let S := scale k hk.ne' correlation
  let T := scale k hk.ne' (D (D correlation))
  let H : 𝓢(ℝ, ℂ) := a^2 • S + (c * k^2) • T
  have hD : HasCompactSupport (D (D correlation) : ℝ → ℂ) := by
    have hderiv (f : 𝓢(ℝ, ℂ)) : (D f : ℝ → ℂ) = deriv f := by
      funext x
      exact SchwartzMap.derivCLM_apply ℂ f x
    rw [hderiv, hderiv]
    exact correlation_support.deriv.deriv
  have hH : HasCompactSupport (H : ℝ → ℂ) := by
    have hs : HasCompactSupport (fun x => (a^2 : ℝ) • S x) :=
      (scale_compact correlation_support hk.ne').comp_left (smul_zero _)
    have ht : HasCompactSupport (fun x => (c * k^2 : ℝ) • T x) :=
      (scale_compact hD hk.ne').comp_left (smul_zero _)
    exact hs.add ht
  let ψ : ℝ → ℂ := fun x => exp (-(frequency x * a)) * H x
  have heq (t : ℝ) : timeKernel ψ t = timeKernel (H : ℝ → ℂ) (t - a) :=
    shifted_kernel _ _ _
  refine ⟨ψ, ⟨?_, hH.mul_left, ?_, ?_, ?_⟩⟩
  · unfold ψ frequency
    fun_prop
  · have hT : Integrable (fun t => ((𝓕⁻ H).compSubConstCLM ℂ a t).re) :=
      (((𝓕⁻ H).compSubConstCLM ℂ a).postcompCLM (@RCLike.reCLM ℂ _)).integrable
    convert hT using 1
    funext t
    rw [heq, timeKernel, ← SchwartzMap.fourierInv_coe, SchwartzMap.compSubConstCLM_apply]
  · simp_rw [heq]
    rw [integral_sub_right_eq_self, integral_kernel]
    change 0 < ((a^2 : ℝ) • S 0 + (c * k^2 : ℝ) • T 0).re
    simpa only [S, T, A, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul,
      scale_apply, mul_zero] using hAk
  · intro t ht
    rw [heq, timeKernel, ← SchwartzMap.fourierInv_coe]
    have hfactor (x : ℝ) :
        (𝓕⁻ H x).re = (a^2 - x^2) * (k⁻¹ * (𝓕⁻ (correlation : ℝ → ℂ) (x / k)).re) := by
      simp only [H, FourierTransform.fourierInv_add, FourierTransform.fourierInv_smul,
        add_apply, smul_apply, Complex.add_re, Complex.real_smul,
        Complex.re_ofReal_mul, S, T, SchwartzMap.fourierInv_coe, inverse_scale _ hk,
        inverse_second_derivative]
      dsimp [c]
      field_simp
      ring
    rw [hfactor]
    apply mul_nonpos_of_nonpos_of_nonneg
    · have hnot : ¬ (0 < t ∧ t < 2 * a) := by
        simpa only [mem_Ioo, show 2 * a = Real.log 2 by dsimp [a]; ring] using ht
      push Not at hnot
      by_cases ht0 : 0 < t
      · nlinarith [hnot ht0, sq_nonneg (t - 2 * a)]
      · nlinarith [sq_nonneg t, mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht0) ha.le]
    · exact mul_nonneg (inv_nonneg.mpr hk.le) (correlation_inverse_nonneg _)

private theorem eventually_two_primes_unconditional {M : ℕ} [NeZero M] {a : ZMod M} (ha : IsUnit a) :
    ∀ᶠ l : ℕ in atTop, ∃ p q : ℕ,
      l < p ∧ p < 2 * l ∧ p.Prime ∧ (p : ZMod M) = a ∧
      l < q ∧ q < 2 * l ∧ q.Prime ∧ (q : ZMod M) = a ∧ p ≠ q :=
  eventually_two_primes ha hasDyadicMinorant

theorem eventually_two_primes_modEq {M a : ℕ} (hM : 0 < M) (ha : a.Coprime M) :
    ∀ᶠ l : ℕ in atTop, ∃ p q : ℕ,
      l < p ∧ p < 2 * l ∧ p.Prime ∧ p ≡ a [MOD M] ∧
      l < q ∧ q < 2 * l ∧ q.Prime ∧ q ≡ a [MOD M] ∧ p ≠ q := by
  let : NeZero M := ⟨hM.ne'⟩
  simpa only [ZMod.natCast_eq_natCast_iff] using
    eventually_two_primes_unconditional ((ZMod.isUnit_iff_coprime a M).2 ha)

end
end D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes
