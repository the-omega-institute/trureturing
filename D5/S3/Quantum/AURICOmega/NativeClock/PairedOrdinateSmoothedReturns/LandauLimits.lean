/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/LandauLimits
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Height and smoothing limits of the count-normalized prime-clock moments. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks
import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.ClosedForms
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.LandauCoefficient
import D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnEnvelope

open Filter Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationMoments D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.OrderedBlockLimits
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantBias (marginalBias)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.LandauCoefficient
open scoped Topology

/-- The coefficient is the sum of the six squared canonical marginal biases divided by thirty-two. -/
theorem quadratic_coefficient_eq_marginals :
    ((marginalBias 2 3)^2 + (marginalBias 2 5)^2 + (marginalBias 2 6)^2 +
     (marginalBias 3 3)^2 + (marginalBias 3 5)^2 + (marginalBias 3 6)^2)/32 =
     quadraticLandauCoefficient := by
  have h53 : (5 : Fin 8) ≠ 3 := by
    intro equal
    have values := congrArg Fin.val equal
    change (5 : ℕ) = 3 at values
    omega
  have h63 : (6 : Fin 8) ≠ 3 := by
    intro equal
    have values := congrArg Fin.val equal
    change (6 : ℕ) = 3 at values
    omega
  have h65 : (6 : Fin 8) ≠ 5 := by
    intro equal
    have values := congrArg Fin.val equal
    change (6 : ℕ) = 5 at values
    omega
  simp only [marginalBias, ite_eq_left rfl, ite_true, ite_eq_right h53, ite_eq_right h63, ite_eq_right h65,
    quadraticLandauCoefficient, coefficientAtPrime]
  ring

/-- At each fixed smoothing order all mixed blocks disappear at the height
scale. The marginal ordered limits determine the two squared return gaps. -/
theorem scaled_return_limits
    (left right : ℕ → ℝ → Fin 8 → ℝ)
    (mixed : ℕ → ℝ → Fin 8 → Fin 8 → ℝ)
    (l r : ℕ → Fin 8 → ℝ)
    (leftH : ∀ M a, a ≠ 0 → Tendsto (fun H => left M H a) atTop (𝓝 (l M a)))
    (rightH : ∀ M a, a ≠ 0 → Tendsto (fun H => right M H a) atTop (𝓝 (r M a)))
    (mixedH : ∀ M a b, a ≠ 0 → b ≠ 0 → Tendsto (fun H => mixed M H a b) atTop (𝓝 0))
    (leftM : ∀ a, a ≠ 0 → Tendsto (fun M => l M a) atTop (𝓝 (marginalBias 2 a)))
    (rightM : ∀ a, a ≠ 0 → Tendsto (fun M => r M a) atTop (𝓝 (marginalBias 3 a))) :
    let L M H := marginalMatrix (left M H)
    let R M H := marginalMatrix (right M H)
    let K M H := correlationMatrix (mixed M H)
    (∃ bell : ℕ → ℝ,
      (∀ M, Tendsto (fun H => (D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm.frobeniusSquared (L M H) +
        D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm.frobeniusSquared (R M H) +
        D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm.frobeniusSquared (K M H))/16) atTop (𝓝 (bell M))) ∧
      Tendsto bell atTop (𝓝 quadraticLandauCoefficient)) ∧
    (∀ M, Tendsto (fun H => D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm.frobeniusSquared (K M H)/12) atTop (𝓝 0)) := by
  dsimp only
  have hLeft (M i j) := marginal_tendsto (leftH M) i j
  have hRight (M i j) := marginal_tendsto (rightH M) i j
  have hJoint (M i j) := correlation_tendsto_zero (mixedH M) i j
  have leftlim i j : Tendsto (fun M => marginalMatrix (l M) i j) atTop
      (𝓝 (marginalBlock (marginalBias 2 3) (marginalBias 2 5) (marginalBias 2 6) i j)) := by
    rw [← marginalMatrix_eq (marginalBias 2)]
    exact marginal_tendsto leftM i j
  have rightlim i j : Tendsto (fun M => marginalMatrix (r M) i j) atTop
      (𝓝 (marginalBlock (marginalBias 3 3) (marginalBias 3 5) (marginalBias 3 6) i j)) := by
    rw [← marginalMatrix_eq (marginalBias 3)]
    exact marginal_tendsto rightM i j
  obtain ⟨height, smooth, rays⟩ :=
    ordered_limits (fun M H => marginalMatrix (left M H)) (fun M H => marginalMatrix (right M H))
      (fun M H => correlationMatrix (mixed M H)) (fun M => marginalMatrix (l M))
      (fun M => marginalMatrix (r M)) _ _ _ _ _ _ hLeft hRight hJoint leftlim rightlim
  rw [quadratic_coefficient_eq_marginals] at smooth
  exact ⟨⟨_, height, smooth⟩, rays⟩

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnEnvelope

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnCoefficients

open Filter Matrix
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantBias (marginalBias)
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationMoments D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnEnvelope D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.LandauCoefficient
open scoped Topology

noncomputable def leftMoment (M : ℕ) (H : ℝ) (a : Fin 8) : ℝ :=
  (jointAverage 2 3 M a 0 H).re

noncomputable def rightMoment (M : ℕ) (H : ℝ) (b : Fin 8) : ℝ :=
  (jointAverage 2 3 M 0 b H).re

noncomputable def mixedMoment (M : ℕ) (H : ℝ) (a b : Fin 8) : ℝ :=
  (jointAverage 2 3 M a b H).re

/-- The two ordered gap coefficients for the reflected physical prime clocks.
The twelve-ray coefficient is zero already at each fixed smoothing order. -/
theorem actual_return_coefficients :
    let L M H := marginalMatrix (leftMoment M H)
    let R M H := marginalMatrix (rightMoment M H)
    let K M H := correlationMatrix (mixedMoment M H)
    (∃ bell : ℕ → ℝ,
      (∀ M, Tendsto (fun H => (frobeniusSquared (L M H) + frobeniusSquared (R M H) +
        frobeniusSquared (K M H))/16) atTop (𝓝 (bell M))) ∧
      Tendsto bell atTop (𝓝 quadraticLandauCoefficient)) ∧
    (∀ M, Tendsto (fun H => frobeniusSquared (K M H)/12) atTop (𝓝 0)) := by
  have left (a : Fin 8) (ha : a ≠ 0) := (twoClock_classification a 0 (Or.inl ha)).1
  have right (b : Fin 8) (hb : b ≠ 0) := (twoClock_classification 0 b (Or.inr hb)).1
  have l (a : Fin 8) : ∃ f : ℕ → ℝ,
      (a ≠ 0 → ∀ M, Tendsto (fun H => leftMoment M H a) atTop (𝓝 (f M))) ∧
      (a ≠ 0 → Tendsto f atTop (𝓝 (marginalBias 2 a))) := by
    by_cases ha : a = 0
    · exact ⟨fun _ => 0, fun h => (h ha).elim, fun h => (h ha).elim⟩
    obtain ⟨f, height, smooth⟩ := left a ha
    refine ⟨fun M => (f M).re, fun _ M => ?_, fun _ => ?_⟩
    · exact Complex.continuous_re.continuousAt.tendsto.comp (height M)
    · simpa [twoClockBias, ha, Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp smooth
  have r (b : Fin 8) : ∃ f : ℕ → ℝ,
      (b ≠ 0 → ∀ M, Tendsto (fun H => rightMoment M H b) atTop (𝓝 (f M))) ∧
      (b ≠ 0 → Tendsto f atTop (𝓝 (marginalBias 3 b))) := by
    by_cases hb : b = 0
    · exact ⟨fun _ => 0, fun h => (h hb).elim, fun h => (h hb).elim⟩
    obtain ⟨f, height, smooth⟩ := right b hb
    refine ⟨fun M => (f M).re, fun _ M => ?_, fun _ => ?_⟩
    · exact Complex.continuous_re.continuousAt.tendsto.comp (height M)
    · simpa [twoClockBias, Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp smooth
  choose ls lH lM using l
  choose rs rH rM using r
  refine scaled_return_limits leftMoment rightMoment mixedMoment (fun M a => ls a M)
    (fun M a => rs a M) (fun M a ha => lH a ha M) (fun M b hb => rH b hb M) ?_ lM
    rM
  intro M a b ha hb
  have mixed := joint_height_limit_mixed Nat.prime_two Nat.prime_three (by decide) ha hb M
  simpa [mixedMoment, Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp mixed

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnCoefficients

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNormalization

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm

private theorem frobeniusSquared_smul {I : Type} [Fintype I]
    (c : ℝ) (A : Matrix I I ℝ) :
    frobeniusSquared (c • A) = c^2 * frobeniusSquared A := by
  unfold frobeniusSquared
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- Scaling all three average action blocks by the inverse height fraction
scales each two-minus-one return difference by its square. -/
theorem squared_height_scale (L R : Matrix (Fin 3) (Fin 3) ℝ)
    (K : Matrix (Fin 9) (Fin 9) ℝ) (H N : ℝ) :
    (frobeniusSquared ((N/H) • L) + frobeniusSquared ((N/H) • R) +
      frobeniusSquared ((N/H) • K))/16 =
        (N/H)^2 * ((frobeniusSquared L + frobeniusSquared R + frobeniusSquared K)/16) ∧
    frobeniusSquared ((N/H) • K)/12 = (N/H)^2 * (frobeniusSquared K/12) := by
  simp only [frobeniusSquared_smul]
  constructor <;> ring

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNormalization

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.HeightNormalization

open Zeta23 D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnCoefficients
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNorm D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnNormalization D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationMoments Matrix
open D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness (PositiveZetaZero ordinate)
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder (positiveCutoff)

noncomputable def count (H : ℝ) : ℕ :=
  ∑ z ∈ positiveCutoff riemannHypothesis H, zeroMult z.val

/-- Moment normalized by the number of actual positive ordinates, with multiplicity. -/
noncomputable def probabilityMoment (p q M : ℕ) (a b : Fin 8) (H : ℝ) : ℝ :=
  ((∑ z ∈ positiveCutoff riemannHypothesis H, (zeroMult z.val : ℂ) *
    (octantShutter p M a (ordinate z) * octantShutter q M b (ordinate z))) /
      (count H : ℂ)).re

private theorem height_moment_factor (p q M : ℕ) (a b : Fin 8) (H : ℝ)
    (hc : count H ≠ 0) :
    (jointAverage p q M a b H).re =
      ((count H : ℝ)/H) * probabilityMoment p q M a b H := by
  let S : ℂ := ∑ z ∈ positiveCutoff riemannHypothesis H, (zeroMult z.val : ℂ) *
    (octantShutter p M a (ordinate z) * octantShutter q M b (ordinate z))
  change (S / (H : ℂ)).re = _
  unfold probabilityMoment
  change (S / (H : ℂ)).re = ((count H : ℝ)/H) * (S / (count H : ℂ)).re
  have hn : (count H : ℝ) ≠ 0 := by exact_mod_cast hc
  rw [← Complex.ofReal_natCast, ← Complex.re_ofReal_mul, Complex.ofReal_div]
  congr 1
  by_cases h : H = 0
  · simp [h]
  · have hH : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    have hN : ((count H : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn
    field_simp

private theorem marginal_smul (f : Fin 8 → ℝ) (c : ℝ) :
    marginalMatrix (fun a => c * f a) = c • marginalMatrix f := by
  ext i j
  by_cases h : i = j <;> simp [marginalMatrix, h, mul_div_assoc]

private theorem correlations_smul (f : Fin 8 → Fin 8 → ℝ) (c : ℝ) :
    correlationMatrix (fun a b => c * f a b) = c • correlationMatrix f := by
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold correlationMatrix
  dsimp only
  split_ifs <;> ring

/-- The actual height-scaled gaps are the normalized return gaps times the square
of the inverse height-to-count ratio. -/
theorem actual_squared_height_factor (M : ℕ) (H : ℝ) (hc : count H ≠ 0) :
    let L := marginalMatrix (fun a => probabilityMoment 2 3 M a 0 H)
    let R := marginalMatrix (fun b => probabilityMoment 2 3 M 0 b H)
    let K := correlationMatrix (fun a b => probabilityMoment 2 3 M a b H)
    let LH := marginalMatrix (leftMoment M H)
    let RH := marginalMatrix (rightMoment M H)
    let KH := correlationMatrix (mixedMoment M H)
    (frobeniusSquared LH + frobeniusSquared RH + frobeniusSquared KH)/16 =
      ((count H : ℝ)/H)^2 * ((frobeniusSquared L + frobeniusSquared R + frobeniusSquared K)/16) ∧
    frobeniusSquared KH/12 = ((count H : ℝ)/H)^2 * (frobeniusSquared K/12) := by
  dsimp only
  have left : leftMoment M H = fun a =>
      ((count H : ℝ)/H) * probabilityMoment 2 3 M a 0 H := by
    funext a
    exact height_moment_factor 2 3 M a 0 H hc
  have right : rightMoment M H = fun b =>
      ((count H : ℝ)/H) * probabilityMoment 2 3 M 0 b H := by
    funext b
    exact height_moment_factor 2 3 M 0 b H hc
  have mixed : mixedMoment M H = fun a b =>
      ((count H : ℝ)/H) * probabilityMoment 2 3 M a b H := by
    funext a b
    exact height_moment_factor 2 3 M a b H hc
  rw [left, right, mixed, marginal_smul, marginal_smul, correlations_smul]
  exact squared_height_scale _ _ _ H (count H)

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.HeightNormalization
