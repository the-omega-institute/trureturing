/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/SignedBinLaw
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The same signed zero supplies both clocks with independent conditional randomization. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerClockLaw
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.LandauLimits
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.GateChannel
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationBlocks

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PrimeClockLaw

open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerClockLaw D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerBins
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.HeightNormalization D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.Walsh
open D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness (PositiveZetaZero ordinate)
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder (positiveCutoff)
open Zeta23
open scoped BigOperators

/-- Conditioned on one actual zero ordinate, the smoothing noises of the two clocks
are independent. The ordinate itself is drawn once, with its actual multiplicity. -/
noncomputable def jointWeight (p q M : ℕ) (H : ℝ) (key : GateLabel) : ℝ :=
  (∑ z ∈ positiveCutoff riemannHypothesis H, (zeroMult z.val : ℝ) *
    (clockWeight p M (ordinate z) key.1 * clockWeight q M (ordinate z) key.2)) /
      (count H : ℝ)

theorem jointWeight_nonnegative (p q M : ℕ) (H : ℝ) (key : GateLabel) :
    0 ≤ jointWeight p q M H key := by
  exact div_nonneg (Finset.sum_nonneg fun z _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ((positive_clock_law p M _).1 _)
      ((positive_clock_law q M _).1 _))) (Nat.cast_nonneg _)

theorem jointWeight_unit_mass (p q M : ℕ) (H : ℝ) (positiveCount : count H ≠ 0) :
    (∑ j, jointWeight p q M H j) = 1 := by
  have h : (count H : ℝ) ≠ 0 := by exact_mod_cast positiveCount
  unfold jointWeight
  rw [← Finset.sum_div, Finset.sum_comm]
  trans (count H : ℝ) / (count H : ℝ)
  · congr 1
    rw [count, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [← Finset.mul_sum]
    have mass : (∑ j : GateLabel, clockWeight p M (ordinate z) j.1 *
        clockWeight q M (ordinate z) j.2) = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, (positive_clock_law q M _).2, mul_one,
        (positive_clock_law p M _).2]
    rw [mass, mul_one]
  · exact div_self h

/-- The physical mask moment of the positive conditional law agrees exactly with
the count-normalized Landau observable. -/
theorem jointWeight_moment (p q M : ℕ) (a b : Fin 8) (H : ℝ) :
    (∑ j : GateLabel, ((walsh a j.1 : ℝ) * (walsh b j.2 : ℝ)) *
      jointWeight p q M H j) = probabilityMoment p q M a b H := by
  have exactComplex :
      (∑ j : GateLabel, ((walsh a j.1 : ℂ) * (walsh b j.2 : ℂ)) *
        (jointWeight p q M H j : ℂ)) =
      (∑ z ∈ positiveCutoff riemannHypothesis H, (zeroMult z.val : ℂ) *
        (octantShutter p M a (ordinate z) * octantShutter q M b (ordinate z))) /
          (count H : ℂ) := by
    simp only [jointWeight, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_natCast, ← mul_div_assoc]
    rw [← Finset.sum_div]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro z _
    rw [← independent_clock_moment p q M (ordinate z) a b, Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    ring
  simpa only [probabilityMoment, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum, Complex.ofReal_re] using congrArg Complex.re exactComplex

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PrimeClockLaw

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PrimeClockBlocks

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.RotationMoments D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedRotationBlocks
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PrimeClockLaw D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.HeightNormalization D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates

private def jointCoordinate (i : Correlation) : Coordinate :=
  ((⟨i.val / 3, by omega⟩ : Axes).succ, (⟨i.val % 3, by omega⟩ : Axes).succ)

/-- The three non-scalar blocks of the actual positive common-reflection law
are the matrices of the count-normalized physical Landau moments. -/
theorem actual_operator_blocks (M : ℕ) (H : ℝ) :
    let T := pairedAction (jointWeight 2 3 M H)
    (∀ i j : Axes, T (i.succ,0) (j.succ,0) =
      marginalMatrix (fun a => probabilityMoment 2 3 M a 0 H) i j) ∧
    (∀ i j : Axes, T (0,i.succ) (0,j.succ) =
      marginalMatrix (fun b => probabilityMoment 2 3 M 0 b H) i j) ∧
    (∀ i j : Correlation, T (jointCoordinate i) (jointCoordinate j) =
      correlationMatrix (fun a b => probabilityMoment 2 3 M a b H) i j) := by
  dsimp only
  have moment (a b : Fin 8) : maskMoment (jointWeight 2 3 M H) a b =
      probabilityMoment 2 3 M a b H := jointWeight_moment 2 3 M a b H
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [pairedAction_left]
    simp only [marginalMatrix, moment]
  · rw [pairedAction_right]
    simp only [marginalMatrix, moment]
  · rw [jointCoordinate, jointCoordinate, pairedAction_correlation]
    unfold correlationMatrix
    dsimp only
    simp only [moment]
    split_ifs <;> first | rfl | contradiction

/-- The actual channel has unit superoperator trace and is self-adjoint
under equal common reflection. -/
theorem actual_operator_trace_and_symmetry (M : ℕ) (H : ℝ) (hc : count H ≠ 0) :
    let T := pairedAction (jointWeight 2 3 M H)
    T.trace = 1 ∧ Tᵀ = T := by
  exact ⟨(pairedAction_trace _).trans (jointWeight_unit_mass 2 3 M H hc),
    pairedAction_symmetric _⟩

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PrimeClockBlocks

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.SignedPrimeClockProtocol

open Matrix D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PairedCoordinates D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PhysicalChannel D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.BellMeasurement
open D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerClockLaw D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.FejerBins D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.PrimeClockLaw D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.HeightNormalization
open D5.S3.Weil.ZeroData.ZetaOrdinatePhaseStiffness (PositiveZetaZero ordinate)
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimePower.SublinearOrder (positiveCutoff)
open Zeta23

private noncomputable def conditionalWeight (p q M : ℕ) (γ : ℝ) (key : GateLabel) : ℝ :=
  clockWeight p M γ key.1 * clockWeight q M γ key.2

private def reverseLabels : GateLabel ≃ GateLabel :=
  Equiv.prodCongr Fin.revPerm Fin.revPerm

private theorem conditional_reflection (p q M : ℕ) (γ : ℝ) (key : GateLabel) :
    conditionalWeight p q M (-γ) (reverseLabels key) = conditionalWeight p q M γ key := by
  have clock (base : ℕ) (bin : Fin 8) : clockWeight base M (-γ) bin.rev = clockWeight base M γ bin := by
    unfold clockWeight
    rw [show -γ * Real.log base / 2 = -(γ * Real.log base / 2) by ring]
    exact binWeight_reflection _ _ _
  change clockWeight p M (-γ) key.1.rev * clockWeight q M (-γ) key.2.rev = _
  rw [clock, clock]
  rfl

/-- Each clock draws its own bin once the common signed ordinate is given. -/
noncomputable def conditionalChannel (p q M : ℕ) (γ : ℝ) : Matrix Coordinate Coordinate ℝ :=
  ∑ key : GateLabel, conditionalWeight p q M γ key • conjugation (physicalGate key)

private theorem negativeChannel_relabel (p q M : ℕ) (γ : ℝ) :
    conditionalChannel p q M (-γ) =
      ∑ key : GateLabel, conditionalWeight p q M γ key • conjugation (physicalGate (reflected key)) := by
  unfold conditionalChannel
  rw [← Equiv.sum_comp reverseLabels
    (fun key => conditionalWeight p q M (-γ) key • conjugation (physicalGate key))]
  simp_rw [conditional_reflection]
  rfl

/-- The physical channel is the average over both signs of the same zero,
weighted by the zero multiplicity and normalized by the positive count. -/
theorem physical_channel_eq_signed_protocol (p q M : ℕ) (H : ℝ) :
    physicalPairedChannel (jointWeight p q M H) =
      (1 / (count H : ℝ)) • ∑ z ∈ positiveCutoff riemannHypothesis H,
        (zeroMult z.val : ℝ) • ((1 / 2 : ℝ) •
          (conditionalChannel p q M (ordinate z) + conditionalChannel p q M (-ordinate z))) := by
  ext i j
  simp only [physicalPairedChannel, Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, jointWeight, conditionalChannel, one_div]
  rw [Finset.mul_sum]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z hz => ?_
  change (∑ key : GateLabel, _) = _
  have negative := congrFun (congrFun (negativeChannel_relabel p q M (ordinate z)) i) j
  simp only [conditionalChannel, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at negative
  rw [negative, ← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro key _
  change (zeroMult z.val : ℝ) * (clockWeight p M (ordinate z) key.1 * clockWeight q M (ordinate z) key.2) *
    (count H : ℝ)⁻¹ * (((1 / 2 : ℝ) • (conjugation (physicalGate key) +
      conjugation (physicalGate (reflected key)))) i j) = _
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, one_div, conditionalWeight]
  ring

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.SignedPrimeClockProtocol
