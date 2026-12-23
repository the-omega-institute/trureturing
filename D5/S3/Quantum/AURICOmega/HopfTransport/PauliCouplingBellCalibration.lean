/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellCalibration
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellCalibration
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: The same correlated phase channel distinguishes raw singlet and uniformly averaged Bell calibration. -/

import D5.S3.Quantum.ProcessReconstruction.HiddenProcessSemigroup
import D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation
import D5.S3.Quantum.Information.Pauli.PauliMatrix
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber

/-! Omega original. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellCalibration

open Matrix Finset
open scoped ComplexOrder MatrixOrder Kronecker BigOperators
open D5.S3.Quantum.Foundation.FinitePreparationChannel
open D5.S3.Quantum.Foundation.FiniteStateChannel
open D5.S3.Quantum.Foundation.FiniteTraceDistance (act)
open D5.S3.Quantum.FiniteDimensional (bornProbability qubitX qubitZ)
open D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (bellProjector)
open D5.S3.QuantumBounds.CHSHWitness (bellDensity bellVector complex_sqrt_two_inv_mul_self)
open D5.S3.Quantum.QubitWitnesses (bellCoefficients)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (Pauli pauliMatrix)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingCycleFiber
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open UnitaryReconstruction (conjugation conjugation_apply)
open UnitaryReconstruction.GibbsHiddenProcess (mix mix_entry)

private abbrev Qubit := Fin 2
abbrev QubitPair := Qubit × Qubit
private abbrev OneQubitMatrix := Matrix Qubit Qubit ℂ
abbrev PairMatrix := Matrix QubitPair QubitPair ℂ

private def phaseEntry (inverse : Bool) (i : Qubit) : ℂ :=
  if i = 1 then if inverse then -Complex.I else Complex.I else 1

private def phaseGate : OneQubitMatrix := diagonal (phaseEntry false)

private def phaseBranchGate (inverse : Bool) : OneQubitMatrix :=
  if inverse then phaseGateᴴ else phaseGate

private def phasePair (inverse : Bool) : PairMatrix :=
  phaseBranchGate inverse ⊗ₖ phaseBranchGate inverse

private theorem phaseBranchGate_diagonal (inverse : Bool) :
    phaseBranchGate inverse = diagonal (phaseEntry inverse) := by
  cases inverse
  · rfl
  · simp only [phaseBranchGate, ite_true, phaseGate, diagonal_conjTranspose]
    congr 1
    funext i
    by_cases h : i = 1 <;> simp [phaseEntry, h]

private theorem phasePair_diagonal (inverse : Bool) :
    phasePair inverse = diagonal fun i => phaseEntry inverse i.1 * phaseEntry inverse i.2 := by
  simp only [phasePair, phaseBranchGate_diagonal, diagonal_kronecker_diagonal]

private theorem phaseBranchGate_conjTranspose (inverse : Bool) :
    (phaseBranchGate inverse)ᴴ = phaseBranchGate (!inverse) := by
  cases inverse <;> simp [phaseBranchGate]

private def phaseConjugation (inverse : Bool) (input : PairMatrix) : PairMatrix :=
  phasePair inverse * input * (phasePair inverse)ᴴ

private def phaseNoiseAction (ε : ℝ) (input : PairMatrix) : PairMatrix :=
  ((1 - (ε : ℂ)) / 2) • (phaseConjugation false input + phaseConjugation true input) +
    (((ε : ℂ) / 4) * input.trace) • (1 : PairMatrix)

private def labelledPauli (k : Fin 4) : OneQubitMatrix := pauliMatrix (![Pauli.I, Pauli.X, Pauli.Y, Pauli.Z] k)

def inputSign (s : Fin 2) : ℝ := if s = 0 then 1 else -1

private def signedProbe (a : Fin 4) (s : Fin 2) : OneQubitMatrix :=
  (1 / 2 : ℂ) • (1 + (inputSign s : ℂ) • labelledPauli a)

private def oneQubitBranch (inverse : Bool) (input : OneQubitMatrix) : OneQubitMatrix :=
  phaseBranchGate inverse * input * (phaseBranchGate inverse)ᴴ

private theorem oneQubitBranch_apply (inverse : Bool) (input : OneQubitMatrix) (i j : Qubit) :
    oneQubitBranch inverse input i j =
      phaseEntry inverse i * input i j * phaseEntry (!inverse) j := by
  unfold oneQubitBranch
  rw [phaseBranchGate_conjTranspose, phaseBranchGate_diagonal inverse,
    phaseBranchGate_diagonal (!inverse), mul_diagonal, diagonal_mul]

private def oneQubitReadout (inverse : Bool) (input observable : OneQubitMatrix) : ℂ :=
  (oneQubitBranch inverse input * observable).trace

private theorem oneQubitReadout_sum (inverse : Bool) (input observable : OneQubitMatrix) :
    oneQubitReadout inverse input observable =
      ∑ i, ∑ j, phaseEntry inverse i * input i j * phaseEntry (!inverse) j * observable j i := by
  simp only [oneQubitReadout, Matrix.trace, Matrix.diag_apply, mul_apply, oneQubitBranch_apply]

private theorem pairedPhaseReadout (inverse : Bool) (left right a b : OneQubitMatrix) :
    (phaseConjugation inverse (left ⊗ₖ right) * (a ⊗ₖ b)).trace =
      oneQubitReadout inverse left a * oneQubitReadout inverse right b := by
  unfold phaseConjugation phasePair oneQubitReadout oneQubitBranch
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul,
    ← mul_kronecker_mul, trace_kronecker]

private theorem phaseNoise_trace_mul (ε : ℝ) (input observable : PairMatrix) :
    (phaseNoiseAction ε input * observable).trace =
      ((1 - (ε : ℂ)) / 2) * ((phaseConjugation false input * observable).trace +
        (phaseConjugation true input * observable).trace) +
        (((ε : ℂ) / 4) * input.trace) * observable.trace := by
  simp [phaseNoiseAction, Matrix.add_mul, Matrix.trace_add, Matrix.trace_smul, mul_add]

private theorem pauli_trace_succ (a : Fin 3) : (labelledPauli a.succ).trace = 0 := by
  fin_cases a <;>
    norm_num [labelledPauli, pauliMatrix, qubitX, qubitZ, Matrix.mul_apply,
      Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]

set_option maxHeartbeats 1000000 in
private theorem diagonalProbeReadout (inverse : Bool) (a : Fin 4) (s : Fin 2) :
    oneQubitReadout inverse (signedProbe a s) (labelledPauli a) =
      if a = 0 then 1 + (inputSign s : ℂ) else if a = 3 then (inputSign s : ℂ) else 0 := by
  cases inverse <;> fin_cases a <;> fin_cases s <;>
    norm_num [oneQubitReadout_sum, phaseEntry, signedProbe, inputSign, labelledPauli, pauliMatrix,
      qubitX, qubitZ, Matrix.mul_apply, Matrix.one_apply, Matrix.ofNat_apply, Fin.sum_univ_two, Complex.I_mul_I] <;>
      apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private def mixedQubit : OneQubitMatrix := (1 / 2 : ℂ) • (1 : OneQubitMatrix)

private theorem mixedBranchTrace (inverse : Bool) :
    oneQubitReadout inverse mixedQubit (1 : OneQubitMatrix) = 1 := by
  cases inverse <;> norm_num [oneQubitReadout_sum, phaseEntry, mixedQubit, Matrix.one_apply,
    Fin.sum_univ_two, Complex.I_mul_I] <;>
      apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

set_option maxHeartbeats 1000000 in
private theorem localBranchSum (a b : Fin 3) (s : Fin 2) :
    oneQubitReadout false (signedProbe a.succ s) (labelledPauli b.succ) +
    oneQubitReadout true (signedProbe a.succ s) (labelledPauli b.succ) =
      if a = 2 ∧ b = 2 then 2 * (inputSign s : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases s <;>
    norm_num [oneQubitReadout_sum, phaseEntry, signedProbe, inputSign, labelledPauli, pauliMatrix,
      qubitX, qubitZ, Matrix.mul_apply, Matrix.one_apply, Matrix.ofNat_apply, Fin.sum_univ_two, Complex.I_mul_I] <;>
      apply Complex.ext <;> norm_num [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

private def localInput (left : Bool) (a : Fin 3) (s : Fin 2) : PairMatrix :=
  if left then signedProbe a.succ s ⊗ₖ mixedQubit else mixedQubit ⊗ₖ signedProbe a.succ s

private def localObservable (left : Bool) (b : Fin 3) : PairMatrix :=
  if left then labelledPauli b.succ ⊗ₖ (1 : OneQubitMatrix)
  else (1 : OneQubitMatrix) ⊗ₖ labelledPauli b.succ

private def localPauliReadout (ε : ℝ) (left : Bool) (a b : Fin 3) (s : Fin 2) : ℝ :=
  (bornProbability (phaseNoiseAction ε (localInput left a s)) (localObservable left b)).re

private theorem localPauliReadout_eq (ε : ℝ) (left : Bool) (a b : Fin 3) (s : Fin 2) :
    localPauliReadout ε left a b s =
      if a = 2 ∧ b = 2 then (1 - ε) * inputSign s else 0 := by
  unfold localPauliReadout bornProbability
  rw [phaseNoise_trace_mul]
  cases left <;>
    simp only [localInput, localObservable, Bool.false_eq_true, ite_false, ite_true,
      trace_kronecker, pauli_trace_succ, zero_mul, mul_zero, add_zero, pairedPhaseReadout,
      mixedBranchTrace, one_mul, mul_one, localBranchSum]
  all_goals
    split_ifs with h
    · rw [show ((1 - (ε : ℂ)) / 2) * (2 * (inputSign s : ℂ)) =
        ((1 - ε) * inputSign s : ℝ) by push_cast; ring]
      simp
    · simp

private def cycleInput (reverse : Bool) (k : Fin 3) (s t : Fin 2) : PairMatrix :=
  signedProbe (observedCycle reverse k).1 s ⊗ₖ signedProbe (observedCycle reverse k).2 t

private def cycleObservable (reverse : Bool) (k : Fin 3) : PairMatrix :=
  labelledPauli (observedCycle reverse k).1 ⊗ₖ labelledPauli (observedCycle reverse k).2

private def rawCycleReadout (ε : ℝ) (reverse : Bool) (k : Fin 3) (s t : Fin 2) : ℝ :=
  (bornProbability (phaseNoiseAction ε (cycleInput reverse k s t)) (cycleObservable reverse k)).re

private theorem rawCycleReadout_eq_zero (ε : ℝ) (reverse : Bool) (k : Fin 3) (s t : Fin 2) :
    rawCycleReadout ε reverse k s t = 0 := by
  unfold rawCycleReadout bornProbability
  rw [phaseNoise_trace_mul]
  have hpauli (a : Fin 4) (ha : a ≠ 0) : (labelledPauli a).trace = 0 := by
    fin_cases a
    · exact (ha rfl).elim
    · exact pauli_trace_succ 0
    · exact pauli_trace_succ 1
    · exact pauli_trace_succ 2
  simp only [cycleInput, cycleObservable, pairedPhaseReadout, diagonalProbeReadout,
    trace_kronecker]
  cases reverse <;> fin_cases k <;>
    norm_num [observedCycle, hpauli]

private def pairPhase (i : QubitPair) : ℂ :=
  (if i.1 = 1 then Complex.I else 1) * (if i.2 = 1 then Complex.I else 1)

private def pairPhaseUnitary : unitaryGroup QubitPair ℂ := by
  refine ⟨diagonal pairPhase, ?_⟩
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [pairPhase, Matrix.diagonal_apply, Matrix.one_apply, Complex.I_mul_I]

private def uniformDensity : DensityState QubitPair := by
  refine ⟨CStarMatrix.ofMatrix ((1 / 4 : ℂ) • (1 : PairMatrix)), ?_, ?_⟩
  · have hm : 0 ≤ (1 / 4 : ℝ) • (1 : PairMatrix) :=
      smul_nonneg (by norm_num) (show 0 ≤ (1 : PairMatrix) from Matrix.PosSemidef.one.nonneg)
    apply map_nonneg CStarMatrix.ofMatrixStarAlgEquiv
    convert hm using 1
    ext i j
    norm_num [Matrix.smul_apply, Complex.real_smul]
  · change ((1 / 4 : ℂ) • (1 : PairMatrix)).trace = 1
    rw [Matrix.trace_smul, Matrix.trace_one]
    norm_num [Fintype.card_prod]

private def uniformReplacement : QuantumChannel QubitPair QubitPair :=
  (finite_preparation_quantum_channel (fun _ : QubitPair => uniformDensity)).choose

private theorem uniformReplacement_apply (A : PairMatrix) :
    act uniformReplacement A = A.trace • ((1 / 4 : ℂ) • (1 : PairMatrix)) :=
  (finite_preparation_quantum_channel
    (fun _ : QubitPair => uniformDensity)).choose_spec A |>.trans
      (by simp [uniformDensity, Matrix.trace, Finset.sum_smul])

def phaseChannel (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) : QuantumChannel QubitPair QubitPair :=
  mix ε he0 he1 uniformReplacement
    (mix (1 / 2) (by norm_num) (by norm_num)
      (conjugation pairPhaseUnitary) (conjugation (star pairPhaseUnitary)))

private theorem starPhase :
    (star pairPhaseUnitary : unitaryGroup QubitPair ℂ).val = diagonal (fun i => star (pairPhase i)) := by
  change (diagonal pairPhase)ᴴ = _
  rw [Matrix.diagonal_conjTranspose]
  rfl

private theorem conjEntry (A : PairMatrix) (i j : QubitPair) :
    act (conjugation pairPhaseUnitary) A i j = pairPhase i * A i j * star (pairPhase j) := by
  change CStarMatrix.ofMatrix.symm ((conjugation pairPhaseUnitary).toCompletelyPositiveMap
    (CStarMatrix.ofMatrix A)) i j = _
  rw [conjugation_apply]
  change (diagonal pairPhase * A * (diagonal pairPhase)ᴴ) i j = _
  rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rfl

private theorem conjStarEntry (A : PairMatrix) (i j : QubitPair) :
    act (conjugation (star pairPhaseUnitary)) A i j = star (pairPhase i) * A i j * pairPhase j := by
  change CStarMatrix.ofMatrix.symm ((conjugation (star pairPhaseUnitary)).toCompletelyPositiveMap
    (CStarMatrix.ofMatrix A)) i j = _
  rw [conjugation_apply, starPhase, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  change star (pairPhase i) * A i j * star (star (pairPhase j)) = _
  rw [star_star]

private theorem phaseChannel_entry (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (A : PairMatrix) (i j : QubitPair) :
    act (phaseChannel ε he0 he1) A i j =
      (1 - (ε : ℂ)) / 2 *
        (pairPhase i * A i j * star (pairPhase j) + star (pairPhase i) * A i j * pairPhase j) +
      (ε : ℂ) / 4 * A.trace * (1 : PairMatrix) i j := by
  rw [phaseChannel, mix_entry, mix_entry, uniformReplacement_apply, conjEntry, conjStarEntry]
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  ring

private def pauliBell (input : Fin 4) : PairMatrix :=
  bellProjector (![3, 1, 0, 2] input)

private def phaseBellPermutation (input : Fin 4) : Fin 4 := ![0, 2, 1, 3] input

private theorem pauliBell_trace (input : Fin 4) : (pauliBell input).trace = 1 := by
  fin_cases input <;>
    norm_num [pauliBell, bellProjector, bellDensity, bellVector, bellCoefficients,
      Matrix.vecMulVec, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      complex_sqrt_two_inv_mul_self]

private theorem phase_i_square : Complex.I ^ 2 = -1 := by
  rw [pow_two, Complex.I_mul_I]

private theorem conj_bell (input : Fin 4) (i j : QubitPair) :
    pairPhase i * pauliBell input i j * star (pairPhase j) =
      pauliBell (phaseBellPermutation input) i j ∧
    star (pairPhase i) * pauliBell input i j * pairPhase j =
      pauliBell (phaseBellPermutation input) i j := by
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  fin_cases input <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [pairPhase, pauliBell, phaseBellPermutation, bellProjector, bellDensity, bellVector,
      bellCoefficients, Matrix.vecMulVec, complex_sqrt_two_inv_mul_self, Complex.I_mul_I]
  all_goals
    ring_nf
    norm_num [phase_i_square]

private theorem bell_state_output (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (input : Fin 4) :
    act (phaseChannel ε he0 he1) (pauliBell input) =
      (1 - (ε : ℂ)) • pauliBell (phaseBellPermutation input) +
        ((ε : ℂ) / 4) • (1 : PairMatrix) := by
  ext i j
  rw [phaseChannel_entry, (conj_bell input i j).1, (conj_bell input i j).2, pauliBell_trace]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem bellBorn (a b : Fin 4) :
    bornProbability (pauliBell a) (pauliBell b) = if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [bornProbability, pauliBell, bellProjector, bellDensity, bellVector, bellCoefficients,
      Matrix.vecMulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, complex_sqrt_two_inv_mul_self]

private def phaseBellProbability (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (input result : Fin 4) : ℝ :=
  (bornProbability (act (phaseChannel ε he0 he1) (pauliBell input)) (pauliBell result)).re

private theorem phaseBellProbability_eq (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (input result : Fin 4) :
    phaseBellProbability ε he0 he1 input result =
      (1 - ε) * (if phaseBellPermutation input = result then 1 else 0) + ε / 4 := by
  rw [phaseBellProbability, bell_state_output]
  unfold bornProbability
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ← bornProbability, bellBorn,
    pauliBell_trace]
  split <;> simp

def rawBellMarginal (ε : ℝ) (i : Fin 4) : ℝ :=
  (1 - ε) * (![1 / 2, 0, 0, 1 / 2] : Fin 4 → ℝ) i + ε / 4

def rawBellXor (ε : ℝ) (i : Fin 4) : ℝ :=
  (1 - ε) * (![1, 0, 0, 0] : Fin 4 → ℝ) i + ε / 4

private theorem xy_gap (m : JointTable) :
    coefficient m (1, 2) =
      (∑ i, ∑ j, m i j) -
      ((∑ j, m 1 j) + (∑ j, m 2 j) + (∑ i, m i 1) + (∑ i, m i 2) +
        xorWeight m 1 + xorWeight m 2 + 2 * xorWeight m 3) +
      2 * (m 0 2 + m 1 0 + 2 * m 1 2 + 2 * m 2 1 + m 2 3 + m 3 1) := by
  norm_num [coefficient, Fintype.sum_prod_type, Fin.sum_univ_four, productSign, sign,
    xorWeight, xor_table, xorTable]
  ring

private theorem forward_xy_lower (ε : ℝ) (m : JointTable)
    (hm : HasMarginals (rawBellMarginal ε) (rawBellMarginal ε) m)
    (hx : ∀ k, xorWeight m k = rawBellXor ε k) :
    1 - 2 * ε ≤ coefficient m (1, 2) := by
  rw [xy_gap, hm.2.1 1, hm.2.1 2, hm.2.2 1, hm.2.2 2, hx 1, hx 2, hx 3]
  simp_rw [hm.2.1]
  norm_num [rawBellMarginal, rawBellXor, Fin.sum_univ_four]
  linarith [hm.1 0 2, hm.1 1 0, hm.1 1 2, hm.1 2 1, hm.1 2 3, hm.1 3 1]

private theorem xorWeight_transpose (m : JointTable) (k : Fin 4) :
    xorWeight (fun i j => m j i) k = xorWeight m k := by
  fin_cases k <;> norm_num [xorWeight, xor_table, xorTable, Fin.sum_univ_four] <;> ring

private theorem coefficient_transpose (m : JointTable) (a b : Fin 4) :
    coefficient (fun i j => m j i) (a,b) = coefficient m (b,a) := by
  unfold coefficient
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  simp [productSign, mul_comm]

private def forwardIndex (k : Fin 3) : Fin 3 := ![2, 1, 0] k

private theorem coefficient_reverse (m : JointTable) (k : Fin 3) :
    coefficient (fun i j => m j i) (observedCycle true k) =
      coefficient m (observedCycle false (forwardIndex k)) := by
  fin_cases k <;> apply coefficient_transpose

private theorem reverse_yx_lower (ε : ℝ) (m : JointTable)
    (hm : HasMarginals (rawBellMarginal ε) (rawBellMarginal ε) m)
    (hx : ∀ k, xorWeight m k = rawBellXor ε k) :
    1 - 2 * ε ≤ coefficient m (2, 1) := by
  rw [← coefficient_transpose m 1 2]
  exact forward_xy_lower ε _ ⟨fun i j => hm.1 j i, hm.2.2, hm.2.1⟩
    (fun k => (xorWeight_transpose m k).trans (hx k))

private theorem raw_bell_tolerance_lower (reverse : Bool) (ε e : ℝ) (g : Fin 3 → ℝ)
    (table : PauliCell → ℝ)
    (hr : realizesCyclicRecord reverse (rawBellMarginal ε) (rawBellMarginal ε)
      (rawBellXor ε) g table) (he : ∀ k, |g k| ≤ e) :
    max 0 (1 - 2 * ε) ≤ e := by
  have he0 : 0 ≤ e := (abs_nonneg _).trans (he 0)
  apply max_le he0
  let m : JointTable := fun i j => table (i,j)
  have hm : HasMarginals (rawBellMarginal ε) (rawBellMarginal ε) m := hr.1
  have hx : ∀ k, xorWeight m k = rawBellXor ε k := hr.2.1
  cases reverse
  · have h : coefficient m (1,2) = g 0 := hr.2.2 0
    exact (forward_xy_lower ε m hm hx).trans (h.symm ▸ (le_abs_self (g 0)).trans (he 0))
  · have h : coefficient m (2,1) = g 2 := hr.2.2 2
    exact (reverse_yx_lower ε m hm hx).trans (h.symm ▸ (le_abs_self (g 2)).trans (he 2))


/-- Average of the sparse attaining table and its simultaneous XOR-Z translate. -/
private def lowWitness (ε : ℝ) : JointTable :=
  ![![(1 - ε) / 2, ε / 8, 0, ε / 8],
    ![0, ε / 8, 0, ε / 8],
    ![ε / 8, 0, ε / 8, 0],
    ![ε / 8, 0, ε / 8, (1 - ε) / 2]]

private theorem lowWitness_laws (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    HasMarginals (rawBellMarginal ε) (rawBellMarginal ε) (lowWitness ε) ∧
    (∀ k, xorWeight (lowWitness ε) k = rawBellXor ε k) ∧
    ∀ k, coefficient (lowWitness ε) (observedCycle false k) =
      (![1 - 2 * ε, 0, 0] : Fin 3 → ℝ) k := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    have hnonneg : 0 ≤ 1 - ε := sub_nonneg.mpr he1
    fin_cases i <;> fin_cases j <;> norm_num [lowWitness] <;> positivity
  · intro i
    fin_cases i <;> norm_num [lowWitness, rawBellMarginal, Fin.sum_univ_four] <;> ring
  · intro j
    fin_cases j <;> norm_num [lowWitness, rawBellMarginal, Fin.sum_univ_four] <;> ring
  · intro k
    fin_cases k <;> norm_num [lowWitness, rawBellXor, xorWeight, xor_table, xorTable,
      Fin.sum_univ_four] <;> ring
  · intro k
    fin_cases k <;> norm_num [lowWitness, coefficient, observedCycle, productSign, sign,
      Fintype.sum_prod_type, Fin.sum_univ_four]
    ring

/-- Interpolation between the zero-readout endpoint at one half and the uniform table. -/
private def highWitness (ε : ℝ) : JointTable :=
  fun i j => (2 - 2 * ε) * lowWitness (1 / 2) i j + (2 * ε - 1) / 16

private theorem highWitness_laws (ε : ℝ) (he0 : 1 / 2 ≤ ε) (he1 : ε ≤ 1) :
    HasMarginals (rawBellMarginal ε) (rawBellMarginal ε) (highWitness ε) ∧
    (∀ k, xorWeight (highWitness ε) k = rawBellXor ε k) ∧
    ∀ k, coefficient (highWitness ε) (observedCycle false k) = 0 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    unfold highWitness
    have hl := (lowWitness_laws (1 / 2) (by norm_num) (by norm_num)).1.1 i j
    exact add_nonneg (mul_nonneg (by linarith) hl) (div_nonneg (by linarith) (by norm_num))
  · intro i
    fin_cases i <;> norm_num [highWitness, lowWitness, rawBellMarginal, Fin.sum_univ_four] <;> ring
  · intro j
    fin_cases j <;> norm_num [highWitness, lowWitness, rawBellMarginal, Fin.sum_univ_four] <;> ring
  · intro k
    fin_cases k <;> norm_num [highWitness, lowWitness, rawBellXor, xorWeight, xor_table,
      xorTable, Fin.sum_univ_four] <;> ring
  · intro k
    fin_cases k <;> norm_num [highWitness, lowWitness, coefficient, observedCycle,
      productSign, sign, Fintype.sum_prod_type, Fin.sum_univ_four] <;> ring

private theorem raw_bell_tolerance_exact (reverse : Bool) (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    let tolerance := max 0 (1 - 2 * ε)
    IsLeast {e : ℝ | ∃ g table,
      realizesCyclicRecord reverse (rawBellMarginal ε) (rawBellMarginal ε)
        (rawBellXor ε) g table ∧ ∀ k, |g k| ≤ e} tolerance := by
  let tolerance := max 0 (1 - 2 * ε)
  have htol : 0 ≤ tolerance := le_max_left _ _
  have hbound (k : Fin 3) : |(![tolerance, 0, 0] : Fin 3 → ℝ) k| ≤ tolerance := by
    fin_cases k
    · change |tolerance| ≤ tolerance
      rw [abs_of_nonneg htol]
    · change |(0 : ℝ)| ≤ tolerance
      simpa only [abs_zero] using htol
    · change |(0 : ℝ)| ≤ tolerance
      simpa only [abs_zero] using htol
  have forward : ∃ m : JointTable,
      HasMarginals (rawBellMarginal ε) (rawBellMarginal ε) m ∧
      (∀ k, xorWeight m k = rawBellXor ε k) ∧
      ∀ k, coefficient m (observedCycle false k) = (![tolerance, 0, 0] : Fin 3 → ℝ) k := by
    by_cases he : ε ≤ 1 / 2
    · have ht : tolerance = 1 - 2 * ε := max_eq_right (by linarith)
      rw [ht]
      exact ⟨lowWitness ε, lowWitness_laws ε he0 he1⟩
    · have ht : tolerance = 0 := max_eq_left (by linarith)
      obtain ⟨hm, hq, hg⟩ := highWitness_laws ε (by linarith) he1
      refine ⟨highWitness ε, hm, hq, ?_⟩
      intro k
      rw [hg, ht]
      fin_cases k <;> rfl
  obtain ⟨m, hm, hq, hread⟩ := forward
  constructor
  · cases reverse
    · exact ⟨![tolerance, 0, 0], fun ij => m ij.1 ij.2, ⟨hm, hq, hread⟩, hbound⟩
    · refine ⟨fun k => (![tolerance, 0, 0] : Fin 3 → ℝ) (forwardIndex k),
        fun ij => m ij.2 ij.1, ?_, ?_⟩
      · exact ⟨⟨fun i j => hm.1 j i, hm.2.2, hm.2.1⟩,
          fun k => (xorWeight_transpose m k).trans (hq k),
          fun k => (coefficient_reverse m k).trans (hread (forwardIndex k))⟩
      · intro k
        exact hbound (forwardIndex k)
  · rintro e ⟨g, table, htable, hbound⟩
    exact raw_bell_tolerance_lower reverse ε e g table htable hbound

/-- XOR-scored Bell law for uniformly chosen input labels, with uniform output noise. -/
private def averagedBellXor (ε : ℝ) (label : Fin 4) : ℝ :=
  ∑ input : Fin 4,
    ((1 - ε) * (if input ^^^ label = phaseBellPermutation input then 1 else 0) + ε / 4) / 4

private theorem averagedBellXor_eq_marginal (ε : ℝ) :
    averagedBellXor ε = rawBellMarginal ε := by
  funext label
  fin_cases label <;>
    norm_num [averagedBellXor, phaseBellPermutation, rawBellMarginal, xor_table, xorTable,
      Fin.sum_univ_four] <;> ring

/-- Independent uniform choices on I and Z, mixed with uniform choices on all labels. -/
private def averagedZeroTable (ε : ℝ) (ij : PauliCell) : ℝ :=
  (1 - ε) * (if (ij.1 = 0 ∨ ij.1 = 3) ∧ (ij.2 = 0 ∨ ij.2 = 3) then 1 / 4 else 0) + ε / 16

private theorem averaged_zero_record (reverse : Bool) (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    realizesCyclicRecord reverse (rawBellMarginal ε) (rawBellMarginal ε)
      (averagedBellXor ε) 0 (averagedZeroTable ε) := by
  rw [averagedBellXor_eq_marginal]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i j
    have ha : 0 ≤ 1 - ε := sub_nonneg.mpr he1
    unfold averagedZeroTable
    exact add_nonneg (mul_nonneg ha (by split_ifs <;> norm_num))
      (div_nonneg he0 (by norm_num))
  · intro i
    fin_cases i <;> norm_num [averagedZeroTable, rawBellMarginal, Fin.sum_univ_four] <;> ring
  · intro j
    fin_cases j <;> norm_num [averagedZeroTable, rawBellMarginal, Fin.sum_univ_four] <;> ring
  · intro label
    fin_cases label <;> norm_num [averagedZeroTable, rawBellMarginal,
      xorWeight, xor_table, xorTable, Fin.sum_univ_four] <;> ring
  · intro k
    cases reverse <;> fin_cases k <;> norm_num [averagedZeroTable, coefficient,
      observedCycle, productSign, sign, Fintype.sum_prod_type, Fin.sum_univ_four] <;> ring

private theorem phasePair_forward :
    phasePair false = diagonal pairPhase := by
  rw [phasePair_diagonal]
  rfl

private theorem phasePair_inverse :
    phasePair true = diagonal (fun i => star (pairPhase i)) := by
  rw [phasePair_diagonal]
  congr 1
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> norm_num [phaseEntry, pairPhase, Complex.I_mul_I]

private theorem phaseChannel_action (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (input : PairMatrix) :
    act (phaseChannel ε he0 he1) input = phaseNoiseAction ε input := by
  ext i j
  rw [phaseChannel_entry]
  simp only [phaseNoiseAction, phaseConjugation, phasePair_forward, phasePair_inverse,
    Matrix.diagonal_conjTranspose, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_eq_mul]
  have hstar : star (fun u : QubitPair => star (pairPhase u)) j = pairPhase j := by
    change star (star (pairPhase j)) = _
    exact star_star _
  rw [hstar]
  rfl

def rawBellObservation (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (result : Fin 4) : ℝ :=
  phaseBellProbability ε he0 he1 0 result

def averagedBellObservation (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (xorLabel : Fin 4) : ℝ :=
  ∑ input : Fin 4, phaseBellProbability ε he0 he1 input (input ^^^ xorLabel) / 4

def localObservation (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (left : Bool)
    (a b : Fin 3) (s : Fin 2) : ℝ :=
  (bornProbability (act (phaseChannel ε he0 he1) (localInput left a s)) (localObservable left b)).re

def cyclicObservation (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (reverse : Bool)
    (k : Fin 3) (s t : Fin 2) : ℝ :=
  (bornProbability (act (phaseChannel ε he0 he1) (cycleInput reverse k s t))
    (cycleObservable reverse k)).re

def balancedObservation (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (reverse : Bool)
    (k : Fin 3) : ℝ :=
  (∑ s, ∑ t, inputSign s * inputSign t * cyclicObservation ε he0 he1 reverse k s t) / 4

private theorem phase_local (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (left : Bool)
    (a b : Fin 3) (s : Fin 2) :
    localObservation ε he0 he1 left a b s =
      if a = b then inputSign s * ∑ i : Fin 4, rawBellMarginal ε i * (sign a.succ i : ℝ) else 0 := by
  rw [localObservation, phaseChannel_action]
  change localPauliReadout ε left a b s = _
  rw [localPauliReadout_eq]
  fin_cases a <;> fin_cases b <;> simp [rawBellMarginal, sign, Fin.sum_univ_four]
  ring

private theorem phase_cycle (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) (reverse : Bool)
    (k : Fin 3) (s t : Fin 2) : cyclicObservation ε he0 he1 reverse k s t = 0 := by
  rw [cyclicObservation, phaseChannel_action]
  exact rawCycleReadout_eq_zero ε reverse k s t

private theorem phase_raw_bell (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    rawBellObservation ε he0 he1 = rawBellXor ε := by
  funext label
  rw [rawBellObservation, phaseBellProbability_eq]
  fin_cases label <;> simp [phaseBellPermutation, rawBellXor]

private theorem phase_avg_bell (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1) :
    averagedBellObservation ε he0 he1 = averagedBellXor ε := by
  funext label
  simp only [averagedBellObservation, phaseBellProbability_eq, averagedBellXor]
  apply Finset.sum_congr rfl
  intro input _
  change ((1 - ε) * (if phaseBellPermutation input = input ^^^ label then (1 : ℝ) else 0)
    + ε / 4) / 4 = _
  by_cases h : phaseBellPermutation input = input ^^^ label
  · simp only [ite_eq_left h, ite_eq_left h.symm]
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]

def phaseTolerance (ε : ℝ) : ℝ := max 0 (1 - 2 * ε)

/-- Exact readouts and shared-table tolerances for the two Bell calibrations. -/
theorem correlated_phase_bell_calibration (ε : ℝ) (he0 : 0 ≤ ε) (he1 : ε ≤ 1)
    (reverse : Bool) :
    let tolerance := phaseTolerance ε
    (∀ left a b s, localObservation ε he0 he1 left a b s =
      if a = b then inputSign s * ∑ i : Fin 4, rawBellMarginal ε i * (sign a.succ i : ℝ) else 0) ∧
    (∀ k s t, cyclicObservation ε he0 he1 reverse k s t = 0) ∧
    rawBellObservation ε he0 he1 = rawBellXor ε ∧
    averagedBellObservation ε he0 he1 = rawBellMarginal ε ∧
    IsLeast {e : ℝ | ∃ (g : Fin 3 → ℝ) (table : PauliCell → ℝ),
      realizesCyclicRecord reverse (rawBellMarginal ε) (rawBellMarginal ε)
        (rawBellObservation ε he0 he1) g table ∧
        ∀ k, |g k - balancedObservation ε he0 he1 reverse k| ≤ e} tolerance ∧
    ∃ table : PauliCell → ℝ, realizesCyclicRecord reverse (rawBellMarginal ε) (rawBellMarginal ε)
      (averagedBellObservation ε he0 he1) (balancedObservation ε he0 he1 reverse) table := by
  have hraw := phase_raw_bell ε he0 he1
  have havg := phase_avg_bell ε he0 he1
  have hb : balancedObservation ε he0 he1 reverse = 0 := by
    funext k
    simp [balancedObservation, phase_cycle]
  refine ⟨phase_local ε he0 he1, phase_cycle ε he0 he1 reverse,
    hraw, havg.trans (averagedBellXor_eq_marginal ε), ?_, ?_⟩
  · rw [hb, hraw]
    simpa only [phaseTolerance, Pi.zero_apply, sub_zero] using raw_bell_tolerance_exact reverse ε he0 he1
  · rw [hb, havg]
    exact ⟨averagedZeroTable ε, averaged_zero_record reverse ε he0 he1⟩

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellCalibration
