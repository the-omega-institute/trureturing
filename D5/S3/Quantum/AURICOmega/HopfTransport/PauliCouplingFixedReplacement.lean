/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement.sharedTableClaim; result=D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement.no_shared_table; claim=D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingFixedReplacement.sharedTableClaim
   digest: A fixed quantum replacement channel separates cyclic Pauli data from a shared table. -/

import D5.S3.Quantum.Foundation.FinitePreparationChannel
import D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation
import D5.S3.Quantum.Information.PartialTraceMutualInformation
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance

/-! Omega original. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingFixedReplacement

open scoped ComplexOrder Kronecker MatrixOrder
open Matrix Convexity
open D5.S3.Quantum.Foundation.FinitePreparationChannel
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.FiniteDimensional (bornProbability qubitX qubitZ)
open D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (bellProjector)
open D5.S3.Quantum.Information.PartialTraceMutualInformation (partialTraceLeft partialTraceRight)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (Pauli pauliMatrix)
open D5.S3.Quantum.PureState.PureStateHandshake (rankOneDensity)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration (observedCycle)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber (realizesCyclicRecord)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleTolerance (uniform_cycle_tolerance)

abbrev QubitPair := Fin 2 × Fin 2
private abbrev PairMatrix := Matrix QubitPair QubitPair ℂ
private abbrev OneQubitMatrix := Matrix (Fin 2) (Fin 2) ℂ

private def replacementVector (ij : QubitPair) : ℂ :=
  if ij.1 = 1 then Complex.I / 2 else if ij.2 = 0 then 1 / 2 else -1 / 2

private def replacementMatrix : PairMatrix := rankOneDensity replacementVector

private theorem conjTwo : (starRingEnd ℂ) 2 = 2 := star_ofNat 2

private theorem imaginaryHalfProduct : (Complex.I / 2) * (-Complex.I / 2) = (1 / 4 : ℂ) := by
  calc
    _ = -(Complex.I * Complex.I) / 4 := by ring
    _ = _ := by norm_num [Complex.I_mul_I]

/-- The fixed output state with cyclic Pauli expectations 1, 1, and -1. -/
def replacementDensity : DensityState QubitPair := by
  refine ⟨CStarMatrix.ofMatrix replacementMatrix, ?_, ?_⟩
  · apply map_nonneg CStarMatrix.ofMatrixStarAlgEquiv
    exact (Matrix.posSemidef_vecMulVec_self_star replacementVector).nonneg
  · change replacementMatrix.trace = 1
    rw [replacementMatrix, rankOneDensity, Matrix.trace_vecMulVec]
    norm_num [dotProduct, replacementVector, Fintype.sum_prod_type, Fin.sum_univ_two,
      star_div₀, conjTwo, Complex.I_mul_I, imaginaryHalfProduct]

private def output (C : QuantumChannel QubitPair QubitPair) (input : PairMatrix) : PairMatrix :=
  CStarMatrix.ofMatrix.symm (C.toCompletelyPositiveMap (CStarMatrix.ofMatrix input))

/-- The channel discards its input and prepares the same pair in every setting. -/
def fixedReplacementChannel : QuantumChannel QubitPair QubitPair :=
  (finite_preparation_quantum_channel (fun _ : QubitPair => replacementDensity)).choose

private theorem fixedReplacement_action (input : PairMatrix) :
    output fixedReplacementChannel input = input.trace • replacementMatrix := by
  have h := (finite_preparation_quantum_channel
    (fun _ : QubitPair => replacementDensity)).choose_spec input
  exact h.trans (by simp [replacementDensity, Matrix.trace, Finset.sum_smul])

private theorem fixedReplacement_of_trace_one (input : PairMatrix) (h : input.trace = 1) :
    output fixedReplacementChannel input = replacementMatrix := by
  rw [fixedReplacement_action, h, one_smul]

private def labelledPauli (k : Fin 4) : OneQubitMatrix :=
  pauliMatrix (![Pauli.I, Pauli.X, Pauli.Y, Pauli.Z] k)

private def positiveProbe (k : Fin 4) : OneQubitMatrix :=
  (1 / 2 : ℂ) • (1 + labelledPauli k)

private def cycleInput (k : Fin 3) : PairMatrix :=
  positiveProbe (observedCycle false k).1 ⊗ₖ positiveProbe (observedCycle false k).2

private def cycleObservable (k : Fin 3) : PairMatrix :=
  labelledPauli (observedCycle false k).1 ⊗ₖ labelledPauli (observedCycle false k).2

private theorem cycleInput_trace (k : Fin 3) : (cycleInput k).trace = 1 := by
  unfold cycleInput
  rw [Matrix.trace_kronecker]
  fin_cases k <;>
    norm_num [positiveProbe, labelledPauli, observedCycle, pauliMatrix, qubitX, qubitZ,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

/-- The selected cross-axis Pauli expectation after the positive-eigenstate product preparation. -/
def positiveCycleReadout (C : QuantumChannel QubitPair QubitPair) (k : Fin 3) : ℝ :=
  (bornProbability (output C (cycleInput k)) (cycleObservable k)).re

private theorem fixedReplacement_marginals :
    partialTraceLeft replacementMatrix = (1 / 2 : ℂ) • (1 : OneQubitMatrix) ∧
      partialTraceRight replacementMatrix = (1 / 2 : ℂ) • (1 : OneQubitMatrix) := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [partialTraceLeft, partialTraceRight, replacementMatrix, rankOneDensity,
      replacementVector, Matrix.vecMulVec, Matrix.one_apply, Fin.sum_univ_two, star_div₀, conjTwo,
      Complex.I_mul_I, imaginaryHalfProduct]

private theorem fixedReplacement_bell (a : Fin 4) :
    (bornProbability replacementMatrix (bellProjector a)).re = 1 / 4 := by
  fin_cases a <;>
    norm_num [bornProbability, replacementMatrix, rankOneDensity, replacementVector,
      bellProjector, D5.S3.QuantumBounds.CHSHWitness.bellDensity,
      D5.S3.QuantumBounds.CHSHWitness.bellVector,
      D5.S3.Quantum.QubitWitnesses.bellCoefficients,
      D5.S3.QuantumBounds.CHSHWitness.complex_sqrt_two_inv_mul_self,
      Matrix.vecMulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, star_div₀, conjTwo, Complex.I_mul_I]

private theorem fixedReplacement_readout (k : Fin 3) :
    positiveCycleReadout fixedReplacementChannel k = (![1, 1, -1] : Fin 3 → ℝ) k := by
  rw [positiveCycleReadout, fixedReplacement_of_trace_one _ (cycleInput_trace k)]
  fin_cases k <;>
    norm_num [bornProbability, replacementMatrix, rankOneDensity, replacementVector, cycleObservable,
      labelledPauli, observedCycle, pauliMatrix, qubitX, qubitZ, Matrix.kronecker_apply,
      Matrix.vecMulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, star_div₀, conjTwo, Complex.I_mul_I]

/-- One fixed two-qubit channel has maximally mixed local outputs and a uniform
standard Bell record. Its positive-input Pauli cycle reaches the record whose
distance from the shared classical table model is exactly two thirds. -/
theorem fixed_replacement_cyclic_separation (p : StdSimplex ℝ (Fin 4))
    (hp : ∀ i, p.weights i = 1 / 4) (k : Fin 3) :
    let readout := positiveCycleReadout fixedReplacementChannel k
    (∀ input : PairMatrix, output fixedReplacementChannel input =
      input.trace • CStarMatrix.ofMatrix.symm replacementDensity.1) ∧
    (∀ input : PairMatrix, input.trace = 1 →
      partialTraceLeft (output fixedReplacementChannel input) = (1 / 2 : ℂ) • (1 : OneQubitMatrix) ∧
      partialTraceRight (output fixedReplacementChannel input) = (1 / 2 : ℂ) • (1 : OneQubitMatrix) ∧
      ∀ a, (bornProbability (output fixedReplacementChannel input) (bellProjector a)).re = p.weights a) ∧
    readout = (![1, 1, -1] : Fin 3 → ℝ) k ∧
    IsLeast {e : ℝ | ∃ h table,
      realizesCyclicRecord false p.weights p.weights p.weights h table ∧
        ∀ a, |h a - positiveCycleReadout fixedReplacementChannel a| ≤ e} (2 / 3) := by
  have hread : positiveCycleReadout fixedReplacementChannel = ![1, 1, -1] :=
    funext fixedReplacement_readout
  have hcube (a : Fin 3) : |positiveCycleReadout fixedReplacementChannel a| ≤ 1 := by
    rw [hread]
    fin_cases a <;> norm_num
  have ht :=
    uniform_cycle_tolerance false p hp (positiveCycleReadout fixedReplacementChannel) hcube
  have htol := (ht.2 hread).1
  refine ⟨fixedReplacement_action, ?_, fixedReplacement_readout k, ?_⟩
  · intro input hinput
    rw [fixedReplacement_of_trace_one input hinput]
    exact ⟨fixedReplacement_marginals.1, fixedReplacement_marginals.2,
      fun a => (fixedReplacement_bell a).trans (hp a).symm⟩
  · simpa only [htol] using ht.1

/-- The fixed channel's measured positive-input record has a common classical
Pauli table with the three uniform calibrations. -/
def sharedTableClaim : Prop :=
  ∃ table, realizesCyclicRecord false (fun _ => 1 / 4) (fun _ => 1 / 4) (fun _ => 1 / 4)
    (positiveCycleReadout fixedReplacementChannel) table

/-- No common classical Pauli table realizes the exact measured record. -/
theorem no_shared_table : ¬ sharedTableClaim := by
  rintro ⟨table, htable⟩
  let p : StdSimplex ℝ (Fin 4) := {
    weights := Finsupp.equivFunOnFinite.symm (fun _ => 1 / 4)
    nonneg := fun _ => by
      change 0 ≤ (1 / 4 : ℝ)
      norm_num
    total := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      change (∑ _ : Fin 4, (1 / 4 : ℝ)) = 1
      norm_num [Fin.sum_univ_four]
  }
  have hp (i : Fin 4) : p.weights i = 1 / 4 := rfl
  have hw : (p.weights : Fin 4 → ℝ) = (fun _ => 1 / 4) := funext hp
  have hleast := (fixed_replacement_cyclic_separation p hp 0).2.2.2
  have impossible : (2 / 3 : ℝ) ≤ 0 :=
    hleast.2 ⟨positiveCycleReadout fixedReplacementChannel, table, by simpa only [hw] using htable,
      by simp⟩
  norm_num at impossible

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingFixedReplacement
