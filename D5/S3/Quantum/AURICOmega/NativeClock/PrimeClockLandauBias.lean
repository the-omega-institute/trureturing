/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.twoClock_classification; instance=D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.jointAverage; result=D5/S3/Quantum/AURICOmega/NativeClock/PrimeClockLandauBias.twoClock_classification
   digest: Actual fixed-base Landau limits for the six visible signed octant biases. -/

import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic
import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Fourier
import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Poisson
import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.ClosedForms
import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates
import D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! Actual fixed-base Landau limits for the six visible signed octant biases. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MixedPrimeBases

private theorem prime_of_power_divisor {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : p ∣ q^a) : p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).1 (hp.dvd_of_dvd_pow h)

/-- A product of nontrivial powers of distinct primes has no Mangoldt mass. -/
theorem mixed_product_not_prime_power {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (different : p ≠ q) (aPos : a ≠ 0) (bPos : b ≠ 0) :
    ¬ IsPrimePow (p^a * q^b) := by
  intro primePower
  obtain ⟨r, c, hr, _, eq⟩ := (isPrimePow_nat_iff _).1 primePower
  have pdiv : p ∣ p^a * q^b := (dvd_pow_self p aPos).trans (dvd_mul_right _ _)
  have qdiv : q ∣ p^a * q^b := (dvd_pow_self q bPos).trans (dvd_mul_left _ _)
  rw [← eq] at pdiv qdiv
  exact different <| (prime_of_power_divisor hp hr pdiv).trans
    (prime_of_power_divisor hq hr qdiv).symm

/-- A positive ratio of powers of distinct primes, with nontrivial denominator,
cannot be a natural number. -/
theorem mixed_ratio_not_natural {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (different : p ≠ q) (bPos : b ≠ 0) (n : ℕ) :
    (p : ℝ)^a / (q : ℝ)^b ≠ (n : ℝ) := by
  intro eq
  have qPos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have cross := (div_eq_iff (pow_ne_zero _ qPos.ne')).1 eq
  have crossNat : p^a = n * q^b := by exact_mod_cast cross
  have divides : q ∣ p^a := by
    rw [crossNat]
    exact (dvd_pow_self q bPos).trans (dvd_mul_left _ _)
  exact different (prime_of_power_divisor hq hp divides).symm

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MixedPrimeBases

namespace D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias

open Filter D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.MixedPrimeBases
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.SignedShutters (signedFrequency)
open scoped Topology ArithmeticFunction

private theorem log_nat_prime_pow {p n : ℕ} :
    Real.log ((p : ℝ) ^ n) = (n : ℝ) * Real.log p := by
  rw [Real.log_pow]

private theorem prime_pow_gt_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    1 < (p : ℝ) ^ n := one_lt_pow₀ (by exact_mod_cast hp.one_lt) hn

/-- Signed products formed from the two prime clocks. Their nonunit positive base, or its
reciprocal, has no Mangoldt contribution. The natural-valued case is exactly the case of a
product of positive powers. -/
private theorem mixed_signed_base {p q n m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (hn : n ≠ 0) (hm : m ≠ 0) (left right : Bool) :
    let x := (if left then (p : ℝ)^n else ((p : ℝ)^n)⁻¹) *
      (if right then (q : ℝ)^m else ((q : ℝ)^m)⁻¹)
    0 < x ∧ x ≠ 1 ∧
      (∀ k : ℕ, x = (k : ℝ) → ¬ IsPrimePow k) ∧
      (∀ k : ℕ, x⁻¹ = (k : ℝ) → ¬ IsPrimePow k) := by
  have hp1 := prime_pow_gt_one hp hn
  have hq1 := prime_pow_gt_one hq hm
  have ep : (0 : ℝ) < (p : ℝ)^n := zero_lt_one.trans hp1
  have eq : (0 : ℝ) < (q : ℝ)^m := zero_lt_one.trans hq1
  have prod_pos : 0 < (p : ℝ)^n * (q : ℝ)^m := mul_pos ep eq
  have prod_large : 1 < (p : ℝ)^n * (q : ℝ)^m := by
    simpa using mul_lt_mul hp1 hq1.le zero_lt_one ep.le
  have prod_nat : ∀ k : ℕ, (p : ℝ)^n * (q : ℝ)^m = (k : ℝ) → ¬ IsPrimePow k := by
    intro k hk
    have hEq : p^n * q^m = k := by exact_mod_cast hk
    rw [← hEq]
    exact mixed_product_not_prime_power hp hq hpq hn hm
  have small_nat (t : ℝ) (ht₀ : 0 < t) (ht₁ : t < 1) (k : ℕ) (hk : t = (k : ℝ)) :
      ¬ IsPrimePow k := by
    rw [hk] at ht₀ ht₁
    have hn : k < 1 := by exact_mod_cast ht₁
    have hp : 0 < k := by exact_mod_cast ht₀
    omega
  have inv_nat (k : ℕ) : ((p : ℝ)^n * (q : ℝ)^m)⁻¹ = (k : ℝ) → ¬ IsPrimePow k :=
    small_nat _ (inv_pos.mpr prod_pos) (inv_lt_one_of_one_lt₀ prod_large) k
  have quotient (a b : ℝ) : a * b⁻¹ = a / b := by rw [div_eq_mul_inv]
  have pquot : ∀ k : ℕ, (p : ℝ)^n / (q : ℝ)^m ≠ (k : ℝ) :=
    mixed_ratio_not_natural hp hq hpq hm
  have qquot : ∀ k : ℕ, (q : ℝ)^m / (p : ℝ)^n ≠ (k : ℝ) :=
    mixed_ratio_not_natural hq hp hpq.symm hn
  have swap_ratio : ((p : ℝ)^n / (q : ℝ)^m)⁻¹ = (q : ℝ)^m / (p : ℝ)^n := by
    simp [inv_div]
  cases left <;> cases right
  · simp only [Bool.false_eq_true, ite_false]
    rw [← mul_inv]
    refine ⟨inv_pos.mpr prod_pos, (inv_lt_one_of_one_lt₀ prod_large).ne, inv_nat, ?_⟩
    simpa using prod_nat
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [mul_comm, quotient]
    refine ⟨div_pos eq ep, by simpa using qquot 1, fun k h => (qquot k h).elim, ?_⟩
    rw [inv_div]
    exact fun k h => (pquot k h).elim
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [quotient]
    refine ⟨div_pos ep eq, by simpa using pquot 1, fun k h => (pquot k h).elim, ?_⟩
    rw [swap_ratio]
    exact fun k h => (qquot k h).elim
  · simpa using And.intro prod_pos (And.intro prod_large.ne' (And.intro prod_nat inv_nat))


private noncomputable def clockFrequency (p n : ℕ) (positive : Bool) : ℝ :=
  D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.SignedShutters.signedFrequency (Real.log p) n positive

private noncomputable def signedPower (p n : ℕ) (positive : Bool) : ℝ :=
  if positive then (p : ℝ)^n else ((p : ℝ)^n)⁻¹

private theorem clockFrequency_eq_log (p n : ℕ) (positive : Bool) :
    clockFrequency p n positive = Real.log (signedPower p n positive) := by
  cases positive <;> simp [clockFrequency, signedFrequency, signedPower, Real.log_pow, Real.log_inv]

open Zeta23
open D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness (PositiveZetaZero ordinate)
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder (positiveCutoff)
open D5.S3.Weil.ZetaExplicit.LandauFixed.Vertical (realMangoldt)

private theorem actual_source (x : ℝ) (hx : 1 < x) :
    Tendsto (modeAverage (positiveCutoff riemannHypothesis)
      (fun z : PositiveZetaZero => zeroMult z.val) ordinate (Real.log x)) atTop
      (𝓝 (((-realMangoldt x / (2*Real.pi*Real.sqrt x) : ℝ)) : ℂ)) := by
  have h := D5.S3.Weil.ZetaExplicit.LandauFixed.Cutoff.actual_fixed_phase_tendsto hx
  unfold modeAverage heightAverage
  simpa [D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave, D5.S3.Weil.DirichletPolynomialMeanSquare.phase,
    Complex.ofReal_mul, mul_comm, mul_left_comm, mul_assoc] using h

private theorem realMangoldt_eq_zero {x : ℝ}
    (h : ∀ k : ℕ, x = (k : ℝ) → ¬ IsPrimePow k) : realMangoldt x = 0 := by
  unfold realMangoldt
  split_ifs with heq
  · exact ArithmeticFunction.vonMangoldt_eq_zero_iff.2 (h _ heq)
  · rfl

/-- All nonconstant mixed harmonics vanish under the fixed-base Landau formula. -/
theorem mixed_mode_zero
    {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (different : p ≠ q)
    (ha : a ≠ 0) (hb : b ≠ 0) (left right : Bool) :
    Tendsto (modeAverage (positiveCutoff riemannHypothesis)
      (fun z : PositiveZetaZero => zeroMult z.val) ordinate
      (clockFrequency p a left + clockFrequency q b right)) atTop (𝓝 0) := by
  let x := signedPower p a left * signedPower q b right
  have bounds : 0 < x ∧ x ≠ 1 ∧
      (∀ k : ℕ, x = (k : ℝ) → ¬ IsPrimePow k) ∧
      (∀ k : ℕ, x⁻¹ = (k : ℝ) → ¬ IsPrimePow k) :=
    mixed_signed_base hp hq different ha hb left right
  have p0 : 0 < (p : ℝ)^a := zero_lt_one.trans (prime_pow_gt_one hp ha)
  have q0 : 0 < (q : ℝ)^b := zero_lt_one.trans (prime_pow_gt_one hq hb)
  have leftPos : 0 < signedPower p a left := by
    cases left <;> simp [signedPower, p0, inv_pos.mpr p0]
  have rightPos : 0 < signedPower q b right := by
    cases right <;> simp [signedPower, q0, inv_pos.mpr q0]
  rw [clockFrequency_eq_log, clockFrequency_eq_log, ← Real.log_mul leftPos.ne' rightPos.ne']
  change Tendsto (modeAverage (positiveCutoff riemannHypothesis)
      (fun z : PositiveZetaZero => zeroMult z.val) ordinate (Real.log x)) atTop (𝓝 0)
  rcases bounds.2.1.lt_or_gt with small | large
  · have inverseLarge : 1 < x⁻¹ := (one_lt_inv₀ bounds.1).2 small
    have hd := actual_source x⁻¹ inverseLarge
    rw [realMangoldt_eq_zero bounds.2.2.2, neg_zero, zero_div, Complex.ofReal_zero] at hd
    have negative := tendsto_negative_mode (c:=0) (by simpa using hd)
    simpa [Real.log_inv] using negative
  · simpa [realMangoldt_eq_zero bounds.2.2.1] using actual_source x large


/-- The two signed harmonics of a single prime clock carry the same real coefficient. -/
theorem marginal_mode
    {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (positive : Bool) :
    Tendsto (modeAverage (positiveCutoff riemannHypothesis)
      (fun z : PositiveZetaZero => zeroMult z.val) ordinate (clockFrequency p a positive)) atTop
      (𝓝 (((-Real.log p / (2*Real.pi*(Real.sqrt p)^a) : ℝ)) : ℂ)) := by
  have h := actual_source ((p : ℝ)^a) (prime_pow_gt_one hp ha)
  have mangoldt : realMangoldt ((p : ℝ)^a) = Real.log p := by
    rw [← Nat.cast_pow, realMangoldt, Nat.floor_natCast, ite_eq_left rfl,
      ArithmeticFunction.vonMangoldt_apply_pow ha, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have p0 : (0 : ℝ) ≤ p := by positivity
  have sqrtPow : Real.sqrt ((p : ℝ)^a) = (Real.sqrt p)^a := by
    clear h mangoldt ha
    induction a with
    | zero => simp
    | succ a ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg p0 a), ih, pow_succ]
  rw [mangoldt, sqrtPow, log_nat_prime_pow] at h
  cases positive
  · simpa [clockFrequency, signedFrequency] using tendsto_negative_mode h
  · simpa [clockFrequency, signedFrequency] using h


open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FejerWeights (multiplier)

private abbrev Modes := ℕ × Bool

private def modeIndices (M : ℕ) : Finset Modes :=
  (Finset.range M) ×ˢ Finset.univ

private noncomputable def finiteShutter (p M : ℕ) (a : Modes → ℂ) (γ : ℝ) : ℂ :=
  ∑ j ∈ modeIndices M, (multiplier M (j.1+1) : ℂ) * a j *
    D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.FiniteFourier.wave γ (clockFrequency p (j.1+1) j.2)

private noncomputable def cutoffAverage (f : ℝ → ℂ) (H : ℝ) : ℂ :=
  heightAverage (positiveCutoff riemannHypothesis)
    (fun z : PositiveZetaZero => zeroMult z.val) ordinate f H

private noncomputable def coefficient (p k : ℕ) : ℂ :=
  (((-Real.log p / (2*Real.pi*(Real.sqrt p)^k) : ℝ)) : ℂ)

/-- At fixed smoothing order a product of nonconstant shutter polynomials at the same
ordinate has height limit zero for distinct prime clocks. -/
theorem mixed_shutter_zero (M : ℕ) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (different : p ≠ q) (a b : Modes → ℂ) :
    Tendsto (cutoffAverage (fun γ => finiteShutter p M a γ * finiteShutter q M b γ))
      atTop (𝓝 0) := by
  exact tendsto_fourier_product_zero _ _ _ (modeIndices M) (modeIndices M)
    (fun j => (multiplier M (j.1+1) : ℂ) * a j)
    (fun j => (multiplier M (j.1+1) : ℂ) * b j)
    (fun j => clockFrequency p (j.1+1) j.2) (fun j => clockFrequency q (j.1+1) j.2)
    (fun j _ k _ => mixed_mode_zero hp hq different (Nat.succ_ne_zero j.1)
      (Nat.succ_ne_zero k.1) j.2 k.2)

/-- A single prime-clock shutter takes the Landau coefficient of each Fourier term. -/
theorem marginal_shutter (M : ℕ) {p : ℕ} (hp : p.Prime) (a : Modes → ℂ) :
    Tendsto (cutoffAverage (finiteShutter p M a)) atTop
      (𝓝 (∑ j ∈ modeIndices M, (multiplier M (j.1+1) : ℂ) * a j *
        coefficient p (j.1+1))) := by
  exact tendsto_fourier _ _ _ (modeIndices M) (fun j => clockFrequency p (j.1+1) j.2)
    (fun j => (multiplier M (j.1+1) : ℂ) * a j) (fun j => coefficient p (j.1+1))
    (fun j _ => marginal_mode hp (Nat.succ_ne_zero j.1) j.2)


open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantFourier D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.SignedShutters
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.PoissonOctants (radius)
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantBias (landauScale marginalBias marginalBias_eq marginalBias_cases marginalBias_three_three)
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OneCallCoordinates (oneQueryVisible oneQueryVisible_iff)

/-- Fejér sum of the selected octant character at the prime clock of ordinate γ. -/
noncomputable def octantShutter (p M : ℕ) (mask : Fin 8) (γ : ℝ) : ℂ :=
  if mask = 0 then 1 else finiteShutter p M (fun j => signedCoefficient mask (j.1+1) j.2) γ

private theorem octantShutter_nonzero (p M : ℕ) {mask : Fin 8} (hm : mask ≠ 0) :
    octantShutter p M mask = finiteShutter p M (fun j => signedCoefficient mask (j.1+1) j.2) := by
  funext γ
  unfold octantShutter
  exact ite_eq_right hm

private theorem octantShutter_zero (p M : ℕ) :
    octantShutter p M 0 = (fun _ => 1) := by
  funext γ
  unfold octantShutter
  exact ite_eq_left rfl

private theorem octantShutter_series (p M : ℕ) {mask : Fin 8} (hm : mask ≠ 0) (γ : ℝ) :
    octantShutter p M mask γ = finiteSeries (Real.log p) M mask γ := by
  simp only [octantShutter, hm, ite_false, finiteSeries, finiteShutter, modeIndices, Finset.sum_product]
  rfl

/-- The smoothed clock obeys exact sign reversal at every ordinate. -/
theorem octantShutter_reflect (p M : ℕ) (mask : Fin 8) (γ : ℝ) :
    octantShutter p M mask (-γ) =
      (if oddMask mask then -1 else 1) * octantShutter p M mask γ := by
  by_cases h : mask = 0
  · subst mask
    have even : oddMask 0 = false := by decide +kernel
    simp [octantShutter, even]
  · rw [octantShutter_series p M h, octantShutter_series p M h]
    exact finiteSeries_reflect _ _ _ _

/-- The conjugate coefficients make the actual Fejér shutter real on real ordinates. -/
theorem octantShutter_real (p M : ℕ) (mask : Fin 8) (γ : ℝ) :
    star (octantShutter p M mask γ) = octantShutter p M mask γ := by
  by_cases h : mask = 0
  · simp [octantShutter, h]
  · rw [octantShutter_series p M h]
    exact finiteSeries_real _ _ _ _

/-- Finite height correction at the two prime clocks on the same actual ordinate. -/
noncomputable def jointAverage (p q M : ℕ) (first second : Fin 8) (H : ℝ) : ℂ :=
  cutoffAverage (fun γ => octantShutter p M first γ * octantShutter q M second γ) H

private theorem coefficient_eq (p n : ℕ) : coefficient p n =
    (↑(landauScale p * (radius p)^n) : ℂ) := by
  unfold coefficient landauScale radius
  congr 1
  rw [inv_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem prime_one_lt {p : ℕ} (hp : p.Prime) : (1 : ℝ) < p := by
  exact_mod_cast hp.one_lt

private theorem radius_bounds {p : ℕ} (hp : p.Prime) : 0 ≤ radius p ∧ radius p < 1 :=
  D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantBias.radius_bounds (prime_one_lt hp)

/-- The first height limit is zero when both Walsh masks select a nonconstant character. -/
theorem joint_height_limit_mixed {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {first second : Fin 8} (hfirst : first ≠ 0) (hsecond : second ≠ 0)
    (M : ℕ) : Tendsto (jointAverage p q M first second) atTop (𝓝 0) := by
  change Tendsto (cutoffAverage (fun γ => octantShutter p M first γ * octantShutter q M second γ))
    atTop (𝓝 0)
  simp only [octantShutter_nonzero p M hfirst, octantShutter_nonzero q M hsecond]
  exact mixed_shutter_zero M hp hq hpq
      (fun j => signedCoefficient first (j.1+1) j.2)
      (fun j => signedCoefficient second (j.1+1) j.2)

/-- The first height limit for one clock and any nonconstant mask. -/
theorem marginal_height_limit {p : ℕ} (hp : p.Prime) {mask : Fin 8}
    (nonzero : mask ≠ 0) (M : ℕ) :
    Tendsto (cutoffAverage (octantShutter p M mask)) atTop
      (𝓝 (landauPolynomial (landauScale p) (radius p) mask M)) := by
  rw [octantShutter_nonzero p M nonzero]
  simpa [landauPolynomial, modeIndices, coefficient_eq] using
    marginal_shutter M hp (fun j => signedCoefficient mask (j.1+1) j.2)

/-- The common complex height coefficient for the marginal masks is real and
has the indicated Poisson value after the ordered smoothing limit. -/
theorem marginal_ordered_poisson {p : ℕ} (hp : p.Prime) (mask : Fin 8) (hm : mask ≠ 0) :
    ∃ limits : ℕ → ℂ,
      (∀ M, Tendsto (cutoffAverage (octantShutter p M mask)) atTop (𝓝 (limits M))) ∧
      Tendsto limits atTop (𝓝 (↑(landauScale p * signedPoisson (radius p) mask) : ℂ)) :=
  ⟨_, marginal_height_limit hp hm,
    landauPolynomial_tendsto (radius_bounds hp).1 (radius_bounds hp).2 _ mask hm⟩

/-- Odd masks have height limit zero even before the smoothing limit. -/
theorem marginal_height_limit_odd {p : ℕ} (hp : p.Prime) {mask : Fin 8}
    (hm : mask ≠ 0) (odd : oddMask mask = true) (M : ℕ) :
    Tendsto (cutoffAverage (octantShutter p M mask)) atTop (𝓝 0) := by
  simpa only [landauPolynomial_odd (landauScale p) (radius p) mask hm odd M] using
    marginal_height_limit hp hm M

/-- An ordered first correction carries its finite-resolution height limits. -/
def OrderedCorrection (values : ℕ → ℝ → ℂ) (result : ℂ) : Prop :=
  ∃ limits : ℕ → ℂ, (∀ M, Tendsto (values M) atTop (𝓝 (limits M))) ∧
    Tendsto limits atTop (𝓝 result)

/-- Evaluate every nonconstant joint octant character for two distinct prime clocks. -/
theorem joint_ordered_correction {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (first second : Fin 8) (nonconstant : first ≠ 0 ∨ second ≠ 0) :
    OrderedCorrection (fun M => jointAverage p q M first second)
      (↑(if first = 0 then marginalBias q second
        else if second = 0 then marginalBias p first else 0) : ℂ) := by
  by_cases hfirst : first = 0
  · have hsecond := nonconstant.resolve_left ((fun h => h hfirst))
    subst first
    have average (M : ℕ) : jointAverage p q M 0 second =
        cutoffAverage (octantShutter q M second) := by
      funext H
      unfold jointAverage
      rw [octantShutter_zero]
      simp only [one_mul]
    unfold OrderedCorrection
    simp only [average, ite_true]
    rw [← marginalBias_eq (prime_one_lt hq) second hsecond]
    exact
      marginal_ordered_poisson hq second hsecond
  · by_cases hsecond : second = 0
    · subst second
      have average (M : ℕ) : jointAverage p q M first 0 =
          cutoffAverage (octantShutter p M first) := by
        funext H
        unfold jointAverage
        rw [octantShutter_zero]
        simp only [mul_one]
      unfold OrderedCorrection
      simp only [average, ite_eq_right hfirst, ite_true]
      rw [← marginalBias_eq (prime_one_lt hp) first hfirst]
      exact marginal_ordered_poisson hp first hfirst
    · simp only [hfirst, hsecond, ite_false, Complex.ofReal_zero]
      exact ⟨fun _ => 0, joint_height_limit_mixed hp hq hpq hfirst hsecond, tendsto_const_nhds⟩


/-- The physical two-clock first correction, expressed in the ordinary mask coordinates. -/
noncomputable def twoClockBias (first second : Fin 8) : ℝ :=
  if first = 0 then marginalBias 3 second
  else if second = 0 then marginalBias 2 first else 0

/-- Select exactly the two groups of three nonconstant even marginal terms. -/
def survivingMaskPair (first second : Fin 8) : Prop :=
  (first = 0 ∧ (second = 3 ∨ second = 5 ∨ second = 6)) ∨
  (second = 0 ∧ (first = 3 ∨ first = 5 ∨ first = 6))

/-- At bases two and three the ordered actual correction is nonzero exactly
on the six ordinary visible marginal entries. All six are negative. -/
theorem twoClock_classification (first second : Fin 8) (nonconstant : first ≠ 0 ∨ second ≠ 0) :
    OrderedCorrection (fun M => jointAverage 2 3 M first second)
      (↑(twoClockBias first second) : ℂ) ∧
    (twoClockBias first second ≠ 0 ↔ survivingMaskPair first second) ∧
    (survivingMaskPair first second →
      twoClockBias first second < 0 ∧ oneQueryVisible first second) := by
  refine ⟨joint_ordered_correction Nat.prime_two Nat.prime_three (by decide) _ _ nonconstant, ?_⟩
  have h₂ := marginalBias_cases (p:=2) (Or.inl rfl) first
  have h₃ := marginalBias_cases (p:=3) (Or.inr rfl) second
  by_cases h₁ : first = 0
  · subst first
    have hs : second ≠ 0 := nonconstant.resolve_left (fun h => h rfl)
    simp only [twoClockBias, ite_true, survivingMaskPair, true_and, hs, false_and, or_false]
    by_cases hm : second = 3 ∨ second = 5 ∨ second = 6
    · rw [ite_eq_left hm] at h₃
      have hv : second.val ≤ 6 := by rcases hm with h|h|h <;> rw [h] <;> decide
      exact ⟨iff_of_true h₃.ne hm, fun _ => ⟨h₃, (oneQueryVisible_iff _ _).2 ⟨by decide,hv⟩⟩⟩
    · simp only [ite_eq_right hm] at h₃
      simp [hm, h₃]
  · by_cases hs : second = 0
    · subst second
      simp only [twoClockBias, ite_true, survivingMaskPair, h₁, false_and,
        true_and, false_or]
      by_cases hm : first = 3 ∨ first = 5 ∨ first = 6
      · rw [ite_eq_left hm] at h₂
        have hv : first.val ≤ 6 := by rcases hm with h|h|h <;> rw [h] <;> decide
        exact ⟨iff_of_true h₂.ne hm, fun _ => ⟨h₂, (oneQueryVisible_iff _ _).2 ⟨hv,by decide⟩⟩⟩
      · simp only [ite_eq_right hm] at h₂
        simp [hm, h₂]
    · simp [twoClockBias, survivingMaskPair, h₁, hs]

/-- The base-three entry is fixed exactly, including its normalization by height. -/
theorem base_three_mask_three :
    OrderedCorrection (fun M => jointAverage 2 3 M 0 3)
      (((-Real.log 3 / (3*Real.pi) : ℝ)) : ℂ) := by
  simpa [twoClockBias, marginalBias_three_three] using
    (twoClock_classification 0 3 (Or.inr (by
      intro h
      have eq := congrArg Fin.val h
      contradiction))).1

end D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias
