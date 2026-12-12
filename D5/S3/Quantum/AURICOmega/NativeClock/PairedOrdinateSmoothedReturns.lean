/- GID: D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered and numerically certified return limits of the two signed zeta clocks. -/

import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.ReturnLimits
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.Depolarization
import D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns.TerminalProtocol

/-! The two physical measurements use the same primes, sampling rule, and height protocol. -/

namespace D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns

open Filter Matrix
open TerminalProtocol
open PrimeClockLaw (jointWeight jointWeight_nonnegative jointWeight_unit_mass)
open PhysicalReturnFormulas (physical_paired_return_formulas)
open PhysicalChannel (physicalGate physicalPairedChannel)
open PairedCoordinates (GateLabel reflected)
open HeightNormalization (count)
open LandauCoefficient (quadraticLandauCoefficient quadratic_landau_coefficient_interval)
open ReturnEnvelope (quadratic_coefficient_eq_marginals)
open ReturnCoefficients (fixedDegreeBell)
open SignedReturnLimits (signedPrimeClockReturns signed_protocol_ordered_limits)
open D5.S3.Quantum.AURICOmega.NativeClock.PrimeClockLandauBias.OctantBias (marginalBias)
open scoped Topology

/-- Sum of the six squared marginal biases with the four-level Bell normalization. -/
noncomputable def bellLimitCoefficient : ℝ :=
  ((marginalBias 2 3)^2 + (marginalBias 2 5)^2 + (marginalBias 2 6)^2 +
    (marginalBias 3 3)^2 + (marginalBias 3 5)^2 + (marginalBias 3 6)^2)/32

/-- For the nonempty cutoff, the doubled signed draw is a probability law.
Its one-use and two-fresh-use expectations give the terminal return readings. -/
theorem signed_clock_terminal_returns (M : ℕ) (H : ℝ) (nonempty : count H ≠ 0) :
    let w := jointWeight 2 3 M H
    let law := drawWeight w
    let bellOne := ∑ d, law d * gateBellReturn (drawGate d)
    let rayOne := ∑ d, law d * gateRayReturn (drawGate d)
    let bellTwo := ∑ ij : Draw × Draw, (law ij.1 * law ij.2) *
      gateBellReturn (drawGate ij.1 * drawGate ij.2)
    let rayTwo := ∑ ij : Draw × Draw, (law ij.1 * law ij.2) *
      gateRayReturn (drawGate ij.1 * drawGate ij.2)
    (∀ d : Draw, 0 ≤ law d) ∧ (∑ d : Draw, law d) = 1 ∧
      bellOne = 1/16 ∧ rayOne = 1/4 ∧
      bellTwo - bellOne = (signedPrimeClockReturns M H).1 ∧
      rayTwo - rayOne = (signedPrimeClockReturns M H).2 ∧
      (∀ k : GateLabel, physicalGate (reflected k) * physicalGate k = 1) := by
  dsimp only
  let w := jointWeight 2 3 M H
  let C := physicalPairedChannel w
  have unit : (∑ k, w k) = 1 := jointWeight_unit_mass 2 3 M H nonempty
  have doubled_unit : (∑ d : Draw, drawWeight w d) = 1 := by
    rw [Fintype.sum_prod_type, ← unit]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.sum_univ_two, drawWeight]
    ring
  obtain ⟨bell1, bell2, ray1, ray2⟩ := independent_word_return_expectations w
  have ⟨baseBell, baseRay, _, _⟩ := physical_paired_return_formulas w unit
  have channel : SignedReturnLimits.signedPrimeClockChannel M H = C :=
    (SignedPrimeClockProtocol.physical_channel_eq_signed_protocol 2 3 M H).symm
  refine ⟨fun d => div_nonneg (jointWeight_nonnegative 2 3 M H d.1) (by norm_num),
    doubled_unit, bell1.trans baseBell, ray1.trans baseRay, ?_, ?_, ?_⟩
  · rw [bell2, bell1, signedPrimeClockReturns, channel]
    ring
  · rw [ray2, ray1, signedPrimeClockReturns, channel]
    ring
  · intro k
    ext i j
    rw [congrFun (congrFun (undo_same_gate k) i) j]
    by_cases eq : i = j <;> simp [Matrix.one_apply, eq]

/-- Taking height before smoothing gives the sum of the six squared Bell
biases and zero for the twelve-ray return. -/
theorem signed_clock_return_limits :
    ((∀ M, Tendsto (fun H => ((count H : ℝ) / H)^2 * (signedPrimeClockReturns M H).1)
        atTop (𝓝 (fixedDegreeBell M))) ∧
      Tendsto fixedDegreeBell atTop (𝓝 bellLimitCoefficient)) ∧
    (∀ M, Tendsto (fun H => ((count H : ℝ) / H)^2 * (signedPrimeClockReturns M H).2)
      atTop (𝓝 0)) := by
  have coefficient : bellLimitCoefficient = quadraticLandauCoefficient :=
    quadratic_coefficient_eq_marginals
  simpa only [coefficient] using signed_protocol_ordered_limits

/-- A rational enclosure of the same six-bias limit in the signed-clock theorem. -/
theorem signed_clock_bell_limit_interval :
    0.0013035879373237332021875 ≤ bellLimitCoefficient ∧
      bellLimitCoefficient ≤ 0.0013035879373237332034375 := by
  have coefficient : bellLimitCoefficient = quadraticLandauCoefficient :=
    quadratic_coefficient_eq_marginals
  rw [coefficient]
  exact quadratic_landau_coefficient_interval

end D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns
