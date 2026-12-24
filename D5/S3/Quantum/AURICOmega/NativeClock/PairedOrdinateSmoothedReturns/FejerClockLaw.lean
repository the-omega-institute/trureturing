/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/FejerClockLaw
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Independent conditional octant probabilities for the exact smoothed prime-clock shutters. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerKernel
import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Poisson
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerBins

open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerKernel
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantFourier
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.SignedShutters
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier MeasureTheory

private theorem wave_pi_periodic (k : ℕ) :
    Function.Periodic (fun s => D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave s (2*k)) Real.pi := by
  intro x
  unfold D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave
  dsimp only
  have phase : Complex.I * (↑((x + Real.pi) * (2 * ↑k)) : ℂ) =
      Complex.I * (↑(x * (2 * ↑k)) : ℂ) + (k:ℂ)*(2*Real.pi*Complex.I) := by
    push_cast
    ring
  rw [phase, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private theorem density_periodic (M : ℕ) : Function.Periodic (density M) Real.pi := by
  intro x
  have waves (k : ℕ) : D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave (x+Real.pi) (2*k) =
      D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave x (2*k) := wave_pi_periodic k x
  unfold density
  simp only [waves]

private theorem continuous_shift_density (M : ℕ) (x : ℝ) :
    Continuous (fun t => density M (x-t)) := by
  unfold density D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave
  fun_prop

/-- Each bin gets the mass of a translated, normalized nonnegative density. -/
noncomputable def binWeight (M : ℕ) (x : ℝ) (j : Fin 8) : ℝ :=
  (∫ t in edge j.val..edge (j.val+1), density M (x-t)) / Real.pi

theorem binWeight_nonnegative (M : ℕ) (x : ℝ) (j : Fin 8) : 0 ≤ binWeight M x j := by
  unfold binWeight
  refine div_nonneg (intervalIntegral.integral_nonneg ?_ (fun _ _ => density_nonnegative _ _)) Real.pi_pos.le
  unfold edge
  push_cast
  nlinarith [Real.pi_pos]

/-- The eight smoothed bin indicators constitute a probability vector. -/
theorem sum_binWeight (M : ℕ) (x : ℝ) : (∑ j, binWeight M x j) = 1 := by
  unfold binWeight
  rw [← Finset.sum_div]
  have reindex := Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ∫ t in edge j..edge (j+1), density M (x-t)) 8
  rw [reindex]
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ =>
    (continuous_shift_density M x).intervalIntegrable _ _)]
  have left : edge 0 = 0 := by simp [edge]
  have right : edge 8 = Real.pi := by unfold edge; push_cast; ring
  rw [left, right, intervalIntegral.integral_comp_sub_left, sub_zero]
  have moved := (density_periodic M).intervalIntegral_add_eq (x-Real.pi) 0
  have recover : x-Real.pi+Real.pi=x := sub_add_cancel _ _
  rw [recover, zero_add, integral_density] at moved
  rw [moved, div_self Real.pi_ne_zero]

private theorem density_even (M : ℕ) (x : ℝ) : density M (-x) = density M x := by
  have harmonic (k : ℕ) : PrimeClockLandauBias.FiniteFourier.wave (-x) (2*k) = (starRingEnd ℂ) (PrimeClockLandauBias.FiniteFourier.wave x (2*k)) := by
    unfold PrimeClockLandauBias.FiniteFourier.wave
    rw [← Complex.exp_conj]
    have two : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
    simp [two]
  unfold density
  simp_rw [harmonic, ← map_sum, Complex.norm_conj]

/-- Reflecting the smoothed clock exactly reverses its bin labels. -/
theorem binWeight_reflection (M : ℕ) (x : ℝ) (j : Fin 8) :
    binWeight M (-x) j.rev = binWeight M x j := by
  unfold binWeight
  rw [(rev_edge j).1, (rev_edge j).2, ← intervalIntegral.integral_comp_sub_left]
  apply congrArg (· / Real.pi)
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show -x-(Real.pi-t) = -(x-t+Real.pi) by ring, density_even]
  exact density_periodic M (x-t)

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FejerWeights (multiplier)

private theorem wave_shift (x t a : ℝ) :
    PrimeClockLandauBias.FiniteFourier.wave (x-t) a = PrimeClockLandauBias.FiniteFourier.wave x a * PrimeClockLandauBias.FiniteFourier.wave t (-a) := by
  unfold PrimeClockLandauBias.FiniteFourier.wave
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

private noncomputable def frequency (k : ℕ) : ℝ := 2*((k:ℝ)+1)

private noncomputable def waveIntegral (a b f : ℝ) : ℂ :=
  ∫ t in a..b, PrimeClockLandauBias.FiniteFourier.wave t f

private theorem continuous_wave_parameter (f : ℝ) : Continuous (fun t => PrimeClockLandauBias.FiniteFourier.wave t f) := by
  unfold PrimeClockLandauBias.FiniteFourier.wave
  fun_prop

private theorem integral_shift_wave (x a b f : ℝ) :
    (∫ t in a..b, PrimeClockLandauBias.FiniteFourier.wave (x-t) f) = PrimeClockLandauBias.FiniteFourier.wave x f * waveIntegral a b (-f) := by
  simp_rw [wave_shift]
  rw [intervalIntegral.integral_const_mul]
  rfl

private noncomputable def binContribution (M : ℕ) (x a b : ℝ) (k : ℕ) : ℂ :=
  (multiplier M (k+1) : ℂ) *
    (PrimeClockLandauBias.FiniteFourier.wave x (frequency k) * waveIntegral a b (-frequency k) +
      PrimeClockLandauBias.FiniteFourier.wave x (-frequency k) * waveIntegral a b (frequency k))

private theorem integrate_density_fourier (M : ℕ) (x a b : ℝ) :
    (↑(∫ t in a..b, density M (x-t)) : ℂ) =
      (↑(b-a) : ℂ) + ∑ k ∈ Finset.range M, binContribution M x a b k := by
  let f (k : ℕ) (t : ℝ) : ℂ := (multiplier M (k+1) : ℂ) *
    (PrimeClockLandauBias.FiniteFourier.wave (x-t) (frequency k) + PrimeClockLandauBias.FiniteFourier.wave (x-t) (-frequency k))
  have integrable_wave (w : ℝ) : IntervalIntegrable (fun t => PrimeClockLandauBias.FiniteFourier.wave (x-t) w) volume a b :=
    ((continuous_wave_parameter w).comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have continuous_term (k : ℕ) : Continuous (f k) :=
    continuous_const.mul (((continuous_wave_parameter _).comp (continuous_const.sub continuous_id)).add
      ((continuous_wave_parameter _).comp (continuous_const.sub continuous_id)))
  have f_eq (t : ℝ) : (density M (x-t) : ℂ) = 1 + ∑ k ∈ Finset.range M, f k t := by
    simpa [f, frequency, Nat.cast_add] using density_fourier M (x-t)
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [f_eq]
  rw [intervalIntegral.integral_add (by exact continuous_const.intervalIntegrable _ _)
    ((continuous_finsetSum _ (fun k _ => continuous_term k)).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, intervalIntegral.integral_finsetSum
    (fun k _ => (continuous_term k).intervalIntegrable _ _)]
  rw [show (b-a) • (1:ℂ) = ((b-a:ℝ):ℂ) by simp [Complex.real_smul]]
  apply congrArg ((↑(b-a) : ℂ) + ·)
  apply Finset.sum_congr rfl
  intro k _
  dsimp only [f, binContribution]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (integrable_wave _) (integrable_wave _), integral_shift_wave,
    integral_shift_wave, neg_neg]

/-- The Walsh moment of the positive smoothed bin distribution is the finite
Fourier shutter at the corresponding half-angle. -/
private theorem integral_bin_wave (a b : ℝ) (n : ℕ) (positive : Bool) :
    (∫ t in a..b, PrimeClockLandauBias.FiniteFourier.wave t (if positive then -(2 * (n : ℝ)) else 2 * (n : ℝ))) =
      ((∫ t in a..b, Real.cos (2*t*n) : ℝ) : ℂ) +
        ((if positive then -(∫ t in a..b, Real.sin (2*t*n))
          else ∫ t in a..b, Real.sin (2*t*n) : ℝ) : ℂ) * Complex.I := by
  have hcos : Continuous (fun t : ℝ => ((Real.cos (2*t*n) : ℝ) : ℂ)) := by fun_prop
  have hsin : Continuous (fun t : ℝ => ((Real.sin (2*t*n) : ℝ) : ℂ) * Complex.I) := by fun_prop
  have shape (t : ℝ) :
      PrimeClockLandauBias.FiniteFourier.wave t (if positive then -(2 * (n : ℝ)) else 2 * (n : ℝ)) =
        ((Real.cos (2*t*n) : ℝ) : ℂ) +
          ((if positive then -(Real.sin (2*t*n)) else Real.sin (2*t*n) : ℝ) : ℂ) * Complex.I := by
    unfold PrimeClockLandauBias.FiniteFourier.wave
    rw [mul_comm, Complex.exp_mul_I]
    cases positive <;> simp [mul_left_comm, mul_assoc, Complex.ofReal_mul, mul_neg]
  simp_rw [shape]
  cases positive
  · simp only [Bool.false_eq_true, ite_false]
    rw [intervalIntegral.integral_add (hcos.intervalIntegrable _ _) (hsin.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
  · simp only [ite_true, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
    rw [intervalIntegral.integral_sub (hcos.intervalIntegrable _ _) (hsin.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]

/-- The real and imaginary bin formulas are the normalized Fourier integral on
the period, expressed as the sum of the eight constant-character intervals. -/
private theorem signedCoefficient_integral (mask : Fin 8) (n : ℕ) (positive : Bool) :
    signedCoefficient mask n positive =
      (∑ j : Fin 8, (walsh mask j : ℂ) *
        (∫ t in edge j.val..edge (j.val+1),
          PrimeClockLandauBias.FiniteFourier.wave t (if positive then -(2 * (n : ℝ)) else 2 * (n : ℝ)))) / (Real.pi : ℂ) := by
  simp_rw [integral_bin_wave]
  cases positive <;> apply Complex.ext
  all_goals simp [signedCoefficient, cosineCoefficient, sineCoefficient, Complex.div_re,
    Complex.div_im, Complex.mul_re, Complex.mul_im, Complex.re_sum, Complex.im_sum]
  all_goals field_simp [Real.pi_ne_zero]; ring_nf
  all_goals simp_rw [show ∀ t : ℝ, t * (n : ℝ) * 2 = (n : ℝ) * t * 2 from
    fun t => by ring]

theorem binWeight_fourier (M : ℕ) (x : ℝ) (mask : Fin 8) (hm : mask ≠ 0) :
    (∑ j : Fin 8, (walsh mask j : ℂ) * (binWeight M x j : ℂ)) =
      finiteSeries 2 M mask x := by
  have width (j : ℕ) : edge (j+1)-edge j = Real.pi/8 := by
    unfold edge
    push_cast
    ring
  have sums : (∑ j : Fin 8, (walsh mask j : ℂ)) = 0 := by
    exact_mod_cast nonconstant_zero_mean mask hm
  let term (k : ℕ) (j : Fin 8) : ℂ :=
    (walsh mask j : ℂ)*binContribution M x (edge j.val) (edge (j.val+1)) k
  have integrate (j : Fin 8) : (binWeight M x j : ℂ) =
      ((Real.pi/8 : ℝ) : ℂ)/(Real.pi : ℂ) +
        (∑ k ∈ Finset.range M, binContribution M x (edge j.val) (edge (j.val+1)) k)/(Real.pi : ℂ) := by
    unfold binWeight
    rw [Complex.ofReal_div, integrate_density_fourier, width, add_div]
  simp only [integrate, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [sums, zero_mul, zero_add]
  have reorder :
      (∑ j : Fin 8, (walsh mask j : ℂ) *
        ((∑ k ∈ Finset.range M, binContribution M x (edge j.val) (edge (j.val+1)) k)/(Real.pi : ℂ))) =
        ∑ k ∈ Finset.range M, (∑ j, term k j)/(Real.pi : ℂ) := by
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, term]
    rw [Finset.sum_comm]
  rw [reorder]
  unfold finiteSeries
  apply Finset.sum_congr rfl
  intro k _
  have coefficient (positive : Bool) :
      (∑ j : Fin 8, (walsh mask j : ℂ) *
          waveIntegral (edge j.val) (edge (j.val+1))
            (if positive then -frequency k else frequency k))/(Real.pi : ℂ) =
        signedCoefficient mask (k+1) positive := by
    rw [signedCoefficient_integral]
    simp [waveIntegral, frequency, Nat.cast_add]
  have splitting (j : Fin 8) :
      term k j = (multiplier M (k+1) : ℂ) *
        (PrimeClockLandauBias.FiniteFourier.wave x (frequency k) * ((walsh mask j : ℂ) *
          waveIntegral (edge j.val) (edge (j.val+1)) (-frequency k)) +
         PrimeClockLandauBias.FiniteFourier.wave x (-frequency k) * ((walsh mask j : ℂ) *
          waveIntegral (edge j.val) (edge (j.val+1)) (frequency k))) := by
    unfold term binContribution
    ring
  simp only [splitting, ← Finset.mul_sum, Finset.sum_add_distrib, mul_div_assoc, add_div,
    Fintype.sum_bool]
  rw [show (∑ j : Fin 8, ↑(walsh mask j) * waveIntegral (edge j.val) (edge (j.val+1))
      (-frequency k))/(Real.pi:ℂ) = signedCoefficient mask (k+1) true by
    simpa using coefficient true]
  rw [show (∑ j : Fin 8, ↑(walsh mask j) * waveIntegral (edge j.val) (edge (j.val+1))
      (frequency k))/(Real.pi:ℂ) = signedCoefficient mask (k+1) false by
    simpa using coefficient false]
  simp [signedFrequency, frequency, Nat.cast_add, mul_comm]
  ring

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerBins

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerClockLaw

open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerBins
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.SignedShutters
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier

/-- Each clock evaluates its positive octant law at the actual half-angle. -/
noncomputable def clockWeight (p M : ℕ) (γ : ℝ) (j : Fin 8) : ℝ :=
  binWeight M (γ * Real.log p / 2) j

theorem positive_clock_law (p M : ℕ) (γ : ℝ) :
    (∀ j, 0 ≤ clockWeight p M γ j) ∧ (∑ j, clockWeight p M γ j) = 1 :=
  ⟨binWeight_nonnegative M _, sum_binWeight M _⟩

private theorem shutter_series (p M : ℕ) {mask : Fin 8} (hm : mask ≠ 0) (γ : ℝ) :
    octantShutter p M mask γ = finiteSeries (Real.log p) M mask γ := by
  rw [octantShutter, ite_eq_right hm]
  change (∑ j ∈ (Finset.range M) ×ˢ (Finset.univ : Finset Bool),
    (D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FejerWeights.multiplier M (j.1+1) : ℂ) *
      signedCoefficient mask (j.1+1) j.2 * PrimeClockLandauBias.FiniteFourier.wave γ (signedFrequency (Real.log p) (j.1+1) j.2)) = _
  rw [Finset.sum_product]
  rfl

private theorem phase_series (p M : ℕ) (γ : ℝ) (mask : Fin 8) :
    finiteSeries 2 M mask (γ * Real.log p / 2) = finiteSeries (Real.log p) M mask γ := by
  unfold finiteSeries
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun sign _ => ?_
  congr 1
  unfold D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave signedFrequency
  cases sign <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    congr 2 <;> ring

/-- Averaging the signed mask on the positive clock law gives the actual shutter. -/
theorem clock_law_moment (p M : ℕ) (γ : ℝ) (mask : Fin 8) :
    (∑ j, (walsh mask j : ℂ) * (clockWeight p M γ j : ℂ)) = octantShutter p M mask γ := by
  have zero_mask (bin : Fin 8) : walsh 0 bin = 1 := by
    simp [walsh]
  by_cases h : mask = 0
  · subst mask
    simp only [zero_mask, Int.cast_one, one_mul, octantShutter, ite_true, ← Complex.ofReal_sum]
    exact_mod_cast (sum_binWeight M (γ * Real.log p / 2))
  · rw [show (∑ j : Fin 8, (walsh mask j : ℂ) * (clockWeight p M γ j : ℂ)) =
      finiteSeries 2 M mask (γ * Real.log p / 2) from binWeight_fourier M _ mask h,
      phase_series, shutter_series p M h _]

/-- The two clocks are independently randomized conditional on the same ordinate,
so their product mask has the joint shutter used in the Landau correction. -/
theorem independent_clock_moment (p q M : ℕ) (γ : ℝ) (a b : Fin 8) :
    (∑ s, ∑ t, ((walsh a s : ℂ) * (walsh b t : ℂ)) *
      ((clockWeight p M γ s : ℂ) * (clockWeight q M γ t : ℂ))) =
      octantShutter p M a γ * octantShutter q M b γ := by
  rw [← clock_law_moment p M γ a, ← clock_law_moment q M γ b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerClockLaw
