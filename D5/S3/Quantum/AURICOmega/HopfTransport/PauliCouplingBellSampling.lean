/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellSampling
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBellSampling
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: Uniform Bell sampling is necessary and sufficient for universal cyclic calibration. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell

/-! Omega original. -/

set_option autoImplicit false
noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellSampling

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder CStarAlgebra
open D5.S3.Quantum.FiniteDimensional (bornProbability qubitX qubitZ QubitMatrix)
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open D5.S3.Quantum.Foundation.FiniteTraceDistance (act)
open UnitaryReconstruction (conjugation_apply)
open UnitaryReconstruction.GibbsHiddenProcess (mix_entry)
open D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (bellProjector)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (pauliMatrix)
open D5.S3.Quantum.QuantumChannels.SicKFidelity.SicKFidelityPauliWeight
  (QubitMap QubitIndex pauli1 pauliN)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell
  (matrixOfChannel signedReadout tomographicLaw bellDifferenceLaw universal_pauli_calibration)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
  (QubitPair PairMatrix OneQubitMatrix labelledPauli rotation productRotation
    rotationChannel reversedAngleChannel singletBell bellXorLaw)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
  (JointTable HasMarginals xorWeight)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
  (sign coefficient productSign observedCycle xor_table xorTable)


/-- Bell preparation from the input law μ, followed by scoring the label difference. -/
def sampledBellLaw (μ : Fin 4 → ℝ) (Λ : QubitMap 2) (k : Fin 4) : ℝ :=
  ∑ u, μ u * (bornProbability (Λ
    (PauliCouplingUniformBell.singletBell u))
    (PauliCouplingUniformBell.singletBell (u ^^^ k))).re

private theorem sampledBellLaw_uniform (Λ : QubitMap 2) (k : Fin 4) :
    sampledBellLaw (fun _ => 1 / 4) Λ k = bellDifferenceLaw Λ k := by
  unfold sampledBellLaw bellDifferenceLaw xorWeight
  refine Finset.sum_congr rfl fun input _ => ?_
  change (1 / 4 : ℝ) * (bornProbability (Λ (PauliCouplingUniformBell.singletBell input))
    (PauliCouplingUniformBell.singletBell (input ^^^ k))).re =
    (bornProbability (Λ (PauliCouplingUniformBell.singletBell input))
      (PauliCouplingUniformBell.singletBell (input ^^^ k))).re / 4
  ring

private abbrev pairBasisIndex : QubitIndex 2 ≃ QubitPair := finTwoArrowEquiv (Fin 2)

private abbrev toPairMatrix : Matrix (QubitIndex 2) (QubitIndex 2) ℂ ≃ₐ[ℂ] PairMatrix :=
  Matrix.reindexAlgEquiv ℂ ℂ pairBasisIndex

private theorem reindex_singletBell (a : Fin 4) :
    toPairMatrix (D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell.singletBell a) =
      bellProjector (![3,1,0,2] a) := by
  ext i j
  change bellProjector (![3,1,0,2] a) (pairBasisIndex (pairBasisIndex.symm i)) (pairBasisIndex (pairBasisIndex.symm j)) = _
  rw [pairBasisIndex.apply_symm_apply, pairBasisIndex.apply_symm_apply]

private theorem pauli1_eq (a : Fin 4) : pauli1 a = labelledPauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli1, labelledPauli, pauliMatrix, qubitX, qubitZ, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_two]

private theorem reindex_pauliN (a b : Fin 4) :
    toPairMatrix (pauliN 2 ((finTwoArrowEquiv (Fin 4)).symm (a,b))) =
      labelledPauli a ⊗ₖ labelledPauli b := by
  rw [← pauli1_eq a, ← pauli1_eq b]
  ext i j
  change (∏ k : Fin 2, pauli1 (((finTwoArrowEquiv (Fin 4)).symm (a,b)) k)
    (pairBasisIndex.symm i k) (pairBasisIndex.symm j k)) = _
  rw [Fin.prod_univ_two]
  rfl

private theorem reindex_trace (A : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    (toPairMatrix A).trace = A.trace := pairBasisIndex.symm.sum_comp fun i => A i i

private theorem reindex_born (A B : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    bornProbability (toPairMatrix A) (toPairMatrix B) = bornProbability A B := by
  rw [bornProbability, ← map_mul, reindex_trace, bornProbability]


-- The signed sum of two preparations is the Pauli matrix, including the
-- identity spectator. Apply linearity before forming the transfer trace.
private def preparationSign (positive : Bool) : ℂ := if positive then 1 else -1

private def preparationScore (a : Fin 4) (positive : Bool) : ℂ :=
  if a = 0 then 1 else preparationSign positive

private def pauliPreparation (a : Fin 4) (positive : Bool) : QubitMatrix :=
  if a = 0 then (1 / 2 : ℂ) • 1
    else (1 / 2 : ℂ) • (1 + preparationSign positive • pauli1 a)

private theorem one_site_signed_preparation (a : Fin 4) (i j : Fin 2) :
    ∑ s : Bool, preparationScore a s * pauliPreparation a s i j = pauli1 a i j := by
  by_cases ha : a = 0
  · subst a
    simp [preparationScore, pauliPreparation, pauli1, Matrix.smul_apply, smul_eq_mul]
  · simp [preparationScore, pauliPreparation, preparationSign, ha, Matrix.smul_apply, smul_eq_mul]
    ring

private theorem signed_readout_trace (Λ : QubitMap 2) (a b : Fin 4) :
    let A := pauliN 2 ((finTwoArrowEquiv (Fin 4)).symm (a,b))
    signedReadout Λ a b = ((Λ A * A).trace / 4).re := by
  let A := pauliN 2 ((finTwoArrowEquiv (Fin 4)).symm (a,b))
  let prep (s t : Bool) :=
    (pauliPreparation a s ⊗ₖ pauliPreparation b t).submatrix pairBasisIndex pairBasisIndex
  have hsum : (∑ s : Bool, ∑ t : Bool, (preparationScore a s * preparationScore b t) • prep s t) = A := by
    ext i j
    change (∑ s : Bool, ∑ t : Bool, (preparationScore a s * preparationScore b t) *
      (pauliPreparation a s (i 0) (j 0) * pauliPreparation b t (i 1) (j 1))) = _
    simp only [A, pauliN, Fin.prod_univ_two]
    change _ = pauli1 a (i 0) (j 0) * pauli1 b (i 1) (j 1)
    rw [← one_site_signed_preparation a, ← one_site_signed_preparation b, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have heq : (∑ s : Bool, ∑ t : Bool, (preparationScore a s * preparationScore b t) *
      bornProbability (Λ (prep s t)) A) = (Λ A * A).trace := by
    calc
      _ = (Λ (∑ s : Bool, ∑ t : Bool,
          (preparationScore a s * preparationScore b t) • prep s t) * A).trace := by
        simp only [bornProbability, map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul,
          Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
      _ = _ := by rw [hsum]
  change (((∑ s : Bool, ∑ t : Bool, (preparationScore a s * preparationScore b t) *
    bornProbability (Λ (prep s t)) A) / 4)).re = ((Λ A * A).trace / 4).re
  rw [heq]

private theorem signed_readout_pair_transfer (Λ : QubitMap 2)
    (P : PairMatrix → PairMatrix)
    (hP : ∀ A : Matrix (QubitIndex 2) (QubitIndex 2) ℂ, toPairMatrix (Λ A) = P (toPairMatrix A))
    (a b : Fin 4) :
    signedReadout Λ a b =
      ((P (labelledPauli a ⊗ₖ labelledPauli b) *
          (labelledPauli a ⊗ₖ labelledPauli b)).trace / 4).re := by
  rw [signed_readout_trace]
  rw [← reindex_trace (_ * _), map_mul, hP, reindex_pauliN]

private def indexChannel {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] [Nonempty b]
    (relabel : a ≃ b) : QuantumChannel a b where
  toCompletelyPositiveMap := CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
    (CStarMatrix.reindexₐ ℂ ℂ relabel)
  trace_preserving := fun X => by
    change (∑ i : b, X (relabel.symm i) (relabel.symm i)) = ∑ i : a, X i i
    exact relabel.symm.sum_comp fun i => X i i

private def pairToArrowChannel (C : QuantumChannel QubitPair QubitPair) : QuantumChannel (QubitIndex 2) (QubitIndex 2) :=
  (indexChannel pairBasisIndex.symm).comp (C.comp (indexChannel pairBasisIndex))

private theorem pairToArrowChannel_matches (C : QuantumChannel QubitPair QubitPair)
    (A : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    Matrix.reindexAlgEquiv ℂ ℂ pairBasisIndex (matrixOfChannel (pairToArrowChannel C) A) =
      CStarMatrix.ofMatrix.symm (C.toCompletelyPositiveMap
        (CStarMatrix.ofMatrix (Matrix.reindexAlgEquiv ℂ ℂ pairBasisIndex A))) := by
  let re := CStarMatrix.reindexₐ ℂ ℂ pairBasisIndex
  apply CStarMatrix.ofMatrix.injective
  change re (re.symm (C.toCompletelyPositiveMap (re (CStarMatrix.ofMatrix A)))) =
    C.toCompletelyPositiveMap (re (CStarMatrix.ofMatrix A))
  exact re.apply_symm_apply _

private theorem sampledBellLaw_pair (μ : Fin 4 → ℝ) (C : QuantumChannel QubitPair QubitPair) (label : Fin 4) :
    sampledBellLaw μ (matrixOfChannel (pairToArrowChannel C)) label = bellXorLaw C μ label := by
  unfold bellXorLaw sampledBellLaw
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← reindex_born, pairToArrowChannel_matches, reindex_singletBell, reindex_singletBell]
  rfl

noncomputable def halfPairLaw (t : Fin 4) (i : Fin 4) : ℝ :=
  if i = 0 ∨ i = t then 1 / 2 else 0

private theorem outside_row_zero (t : Fin 4) (m : JointTable)
    (hm : HasMarginals (halfPairLaw t) (halfPairLaw t) m)
    (i j : Fin 4) (hi : ¬ (i = 0 ∨ i = t)) : m i j = 0 := by
  have hsum : (∑ j, m i j) = 0 := by simp only [hm.2.1, halfPairLaw, hi, ite_false]
  exact (sum_eq_zero_iff_of_nonneg (fun j _ => hm.1 i j)).mp hsum j (mem_univ j)

private theorem outside_column_zero (t : Fin 4) (m : JointTable)
    (hm : HasMarginals (halfPairLaw t) (halfPairLaw t) m)
    (i j : Fin 4) (hj : ¬ (j = 0 ∨ j = t)) : m i j = 0 := by
  have hsum : (∑ i, m i j) = 0 := by simp only [hm.2.2, halfPairLaw, hj, ite_false]
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => hm.1 i j)).mp hsum i (mem_univ i)

private theorem sign_on_feasible_entry (t : Fin 4) (ht : t ≠ 0) (m : JointTable)
    (hm : HasMarginals (halfPairLaw t) (halfPairLaw t) m) (a b i j : Fin 4)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hat : a ≠ t) (hbt : b ≠ t) :
    m i j * (productSign (a,b) (i,j) : ℝ) =
      2 * (if j = i then m i j else 0) - m i j := by
  by_cases hi : i = 0 ∨ i = t
  · by_cases hj : j = 0 ∨ j = t
    · rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        simp [productSign, sign, ht, Ne.symm ht, ha0, hb0, hat, hbt] <;> ring
    · rw [outside_column_zero t m hm i j hj]
      simp
  · rw [outside_row_zero t m hm i j hi]
    simp

private theorem coefficient_half_pair (t : Fin 4) (ht : t ≠ 0) (m : JointTable)
    (hm : HasMarginals (halfPairLaw t) (halfPairLaw t) m) (a b : Fin 4)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hat : a ≠ t) (hbt : b ≠ t) :
    coefficient m (a,b) = 2 * xorWeight m 0 - 1 := by
  have total : (∑ i, ∑ j, m i j) = 1 := by
    simp_rw [hm.2.1]
    fin_cases t
    · exact (ht rfl).elim
    · norm_num [halfPairLaw, Fin.sum_univ_four]
    · norm_num [halfPairLaw, Fin.sum_univ_four]
    · norm_num [halfPairLaw, Fin.sum_univ_four]
  have hdiag : (∑ i, m i i) = xorWeight m 0 := by
    norm_num [xorWeight, xor_table, xorTable, Fin.sum_univ_four]
  unfold coefficient
  rw [Fintype.sum_prod_type]
  have hentry (i j : Fin 4) := sign_on_feasible_entry t ht m hm a b i j ha0 hb0 hat hbt
  simp only [hentry]
  have hinner (i : Fin 4) : (∑ j, (if j = i then m i j else 0)) = m i i := by simp
  simp only [sum_sub_distrib, ← mul_sum, hinner, hdiag, total]

def avoidsAxis (t : Fin 4) (a : Fin 4 × Fin 4) : Prop :=
  a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ a.1 ≠ t ∧ a.2 ≠ t

instance (t : Fin 4) (a : Fin 4 × Fin 4) : Decidable (avoidsAxis t a) :=
  inferInstanceAs (Decidable (a.1 ≠ 0 ∧ a.2 ≠ 0 ∧ a.1 ≠ t ∧ a.2 ≠ t))

private theorem exists_unique_cycle_avoiding_axis :
    ∀ (reverse : Bool) (t : Fin 4), t ≠ 0 → ∃! k : Fin 3, avoidsAxis t (observedCycle reverse k) := by
  suffices h : ∀ (reverse : Bool) (t : Fin 4), t ≠ 0 →
      ∃ k : Fin 3, avoidsAxis t (observedCycle reverse k) ∧
        ∀ j : Fin 3, avoidsAxis t (observedCycle reverse j) → j = k by
    exact h
  decide

private def quarter : ℝ := Real.sqrt (1 / 2)

private theorem quarter_sq : quarter ^ 2 = 1 / 2 :=
  Real.sq_sqrt (by norm_num)

private theorem quarter_circle : quarter ^ 2 + quarter ^ 2 = 1 := by
  rw [quarter_sq]
  norm_num

private def quarterRotationChannel (axis : Fin 4) : QuantumChannel QubitPair QubitPair :=
  reversedAngleChannel axis quarter quarter quarter_circle true

private def quarterFactor (axis : Fin 4) (reverseAngle : Bool) : OneQubitMatrix :=
  1 + (if reverseAngle then -Complex.I else Complex.I) • labelledPauli axis

private def quarterOperator (axis : Fin 4) (reverseAngle : Bool) : PairMatrix :=
  (1 / 2 : ℂ) • (quarterFactor axis reverseAngle ⊗ₖ quarterFactor axis reverseAngle)

private theorem quarterRotation_eq (axis : Fin 4) (reverseAngle : Bool) :
    productRotation axis quarter (if reverseAngle then -quarter else quarter) true =
      quarterOperator axis reverseAngle := by
  have hq : (quarter : ℂ)^2 = 1 / 2 := by
    simpa using congrArg Complex.ofReal quarter_sq
  have hfactor :
      rotation axis quarter (if reverseAngle then -quarter else quarter) =
        (quarter : ℂ) • quarterFactor axis reverseAngle := by
    cases reverseAngle <;>
      simp [quarterFactor, PauliCouplingBiasedBell.rotation, smul_add, smul_smul]
  simp only [productRotation, ite_true, hfactor, quarterOperator, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul, ← pow_two, hq]

set_option maxHeartbeats 500000 in
private theorem quarterChannel_apply (axis : Fin 4) (A : PairMatrix) :
    act (quarterRotationChannel axis) A =
      (1 / 2 : ℂ) • ((quarterOperator axis false * A * (quarterOperator axis false)ᴴ) +
        (quarterOperator axis true * A * (quarterOperator axis true)ᴴ)) := by
  have hbranch (reverseAngle : Bool) (h :
      quarter ^ 2 + (if reverseAngle then -quarter else quarter) ^ 2 = 1) :
      act (rotationChannel axis quarter (if reverseAngle then -quarter else quarter) h true) A =
        quarterOperator axis reverseAngle * A * (quarterOperator axis reverseAngle)ᴴ := by
    calc
      _ = productRotation axis quarter (if reverseAngle then -quarter else quarter) true *
            A * (productRotation axis quarter (if reverseAngle then -quarter else quarter) true)ᴴ :=
        by exact conjugation_apply _ _
      _ = _ := by rw [quarterRotation_eq]
  unfold quarterRotationChannel reversedAngleChannel
  ext i j
  rw [mix_entry]
  have hpos := hbranch false quarter_circle
  have hneg := hbranch true (by simpa using quarter_circle)
  simp only [Bool.false_eq_true, ite_false, ite_true] at hpos hneg
  rw [hpos, hneg]
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sub]
  ring

private theorem quarterFactor_trace (axis a : Fin 4) (ht : axis ≠ 0) (reverseAngle : Bool) :
    ((quarterFactor axis reverseAngle * labelledPauli a * (quarterFactor axis reverseAngle)ᴴ) *
      labelledPauli a).trace = if a = 0 ∨ a = axis then 4 else 0 := by
  fin_cases axis <;> fin_cases a <;> cases reverseAngle <;>
    apply Complex.ext <;>
    norm_num [quarterFactor, labelledPauli, pauliMatrix, qubitX, qubitZ, Matrix.trace,
      Matrix.diag_apply, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.I_mul_I, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im] at *

private theorem quarterOperator_trace (axis a b : Fin 4) (ht : axis ≠ 0) (reverseAngle : Bool) :
    ((quarterOperator axis reverseAngle * (labelledPauli a ⊗ₖ labelledPauli b) *
      (quarterOperator axis reverseAngle)ᴴ) * (labelledPauli a ⊗ₖ labelledPauli b)).trace =
      if (a = 0 ∨ a = axis) ∧ (b = 0 ∨ b = axis) then 4 else 0 := by
  unfold quarterOperator
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
    Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_kronecker_mul, Matrix.trace_smul,
    Matrix.trace_kronecker, quarterFactor_trace axis _ ht reverseAngle]
  by_cases ha : a = 0 ∨ a = axis <;> by_cases hb : b = 0 ∨ b = axis <;>
    norm_num [ha, hb, smul_eq_mul]

private theorem signed_quarter (axis a b : Fin 4) (ht : axis ≠ 0) :
    signedReadout (matrixOfChannel (pairToArrowChannel (quarterRotationChannel axis))) a b =
      if (a = 0 ∨ a = axis) ∧ (b = 0 ∨ b = axis) then 1 else 0 := by
  rw [signed_readout_pair_transfer _ (act (quarterRotationChannel axis))
    (pairToArrowChannel_matches (quarterRotationChannel axis))]
  rw [quarterChannel_apply, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add,
    quarterOperator_trace axis a b ht false, quarterOperator_trace axis a b ht true]
  split <;> norm_num [smul_eq_mul, Complex.div_re]

private theorem localLaw_quarter (axis : Fin 4) (ht : axis ≠ 0) (left : Bool) :
    tomographicLaw (fun a => if left then signedReadout (matrixOfChannel (pairToArrowChannel
      (quarterRotationChannel axis))) a 0 else signedReadout (matrixOfChannel (pairToArrowChannel
      (quarterRotationChannel axis))) 0 a) = halfPairLaw axis := by
  funext i
  unfold tomographicLaw
  cases left <;> simp only [Bool.false_eq_true, ite_false, ite_true, signed_quarter axis _ _ ht,
    true_or, true_and, and_true] <;> rw [Fin.sum_univ_four]
  all_goals
    fin_cases axis <;> fin_cases i <;> norm_num [halfPairLaw, sign, Fin.sum_univ_four] at *

private theorem signed_cross_quarter (axis a b : Fin 4)
    (ht : axis ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    signedReadout (matrixOfChannel (pairToArrowChannel (quarterRotationChannel axis))) a b = 0 := by
  rw [signed_quarter axis a b ht]
  by_cases h : a = axis
  · have hb' : b ≠ axis := fun he => hab (h.trans he.symm)
    simp [ha, hb, hb']
  · simp [ha, h]

set_option maxHeartbeats 2500000 in
private theorem quarterOperator_bell (axis a : Fin 4) (ht : axis ≠ 0) (reverseAngle : Bool) :
    (bornProbability (quarterOperator axis reverseAngle * singletBell a *
      (quarterOperator axis reverseAngle)ᴴ) (singletBell a)).re =
      if a = 0 ∨ a = axis then 1 else 0 := by
  fin_cases axis
  · exact (ht rfl).elim
  all_goals
    fin_cases a <;> cases reverseAngle <;>
      norm_num [bornProbability, quarterOperator, quarterFactor, singletBell, bellProjector,
        D5.S3.QuantumBounds.CHSHWitness.bellDensity, D5.S3.QuantumBounds.CHSHWitness.bellVector,
        D5.S3.QuantumBounds.CHSHWitness.complex_sqrt_two_inv_mul_self,
        D5.S3.Quantum.QubitWitnesses.bellCoefficients, Matrix.vecMulVec, Matrix.trace,
        Matrix.diag_apply, Matrix.conjTranspose_apply, Matrix.mul_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.kronecker_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, labelledPauli, pauliMatrix, qubitX, qubitZ,
        smul_eq_mul, Complex.I_mul_I, Complex.div_re]

private theorem bellZero_quarter (μ : Fin 4 → ℝ) (axis : Fin 4) (ht : axis ≠ 0) :
    sampledBellLaw μ (matrixOfChannel (pairToArrowChannel (quarterRotationChannel axis))) 0 =
      μ 0 + μ axis := by
  rw [sampledBellLaw_pair]
  have hx : ∀ a : Fin 4, a ^^^ 0 = a := by decide
  have hentry (a : Fin 4) :
      (bornProbability (act (quarterRotationChannel axis) (singletBell a)) (singletBell a)).re =
        if a = 0 ∨ a = axis then 1 else 0 := by
    rw [quarterChannel_apply]
    unfold bornProbability
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
    simp only [smul_eq_mul, Complex.mul_re, Complex.add_re]
    norm_num
    change (1 / 2) * ((bornProbability (quarterOperator axis false * singletBell a *
      (quarterOperator axis false)ᴴ) (singletBell a)).re +
      (bornProbability (quarterOperator axis true * singletBell a *
      (quarterOperator axis true)ᴴ) (singletBell a)).re) = _
    rw [quarterOperator_bell axis a ht false, quarterOperator_bell axis a ht true]
    split <;> norm_num
  unfold bellXorLaw
  simp_rw [hx, hentry]
  rw [Fin.sum_univ_four]
  fin_cases axis <;> norm_num at *

private theorem exists_unbalanced_pair (μ : Fin 4 → ℝ) (total : ∑ i, μ i = 1)
    (nonuniform : ¬ ∀ i, μ i = 1 / 4) :
    ∃ t : Fin 4, t ≠ 0 ∧ μ 0 + μ t ≠ 1 / 2 := by
  by_contra! balanced
  have h1 := balanced 1 (by decide)
  have h2 := balanced 2 (by decide)
  have h3 := balanced 3 (by decide)
  rw [Fin.sum_univ_four] at total
  apply nonuniform
  intro i
  fin_cases i
  · change μ 0 = 1 / 4
    linarith
  · change μ 1 = 1 / 4
    linarith
  · change μ 2 = 1 / 4
    linarith
  · change μ 3 = 1 / 4
    linarith

private theorem observed_axes_distinct :
    ∀ (reverse : Bool) (k : Fin 3),
      (observedCycle reverse k).1 ≠ 0 ∧ (observedCycle reverse k).2 ≠ 0 ∧
        (observedCycle reverse k).1 ≠ (observedCycle reverse k).2 := by decide

/-- The same fixed quarter-angle channel supplies both local laws and the Bell
law in the incompatibility witness. -/
def calibrationWitnessChannel (axis : Fin 4) : QuantumChannel (QubitIndex 2) (QubitIndex 2) :=
  pairToArrowChannel (quarterRotationChannel axis)

/-- Uniform Bell sampling is necessary and sufficient for universal shared
calibration on either directed cycle. An unbalanced half-pair on a fixed
quarter-angle channel gives a measured zero and a forced nonzero coefficient. -/
theorem uniform_bell_sampling_cycle_iff (μ : Fin 4 → ℝ) (total : ∑ a, μ a = 1) :
    let q0 := fun axis => sampledBellLaw μ (matrixOfChannel (calibrationWitnessChannel axis)) 0
    ((∀ a, μ a = 1 / 4) ↔
      ∀ (C : QuantumChannel (QubitIndex 2) (QubitIndex 2)) (reverse : Bool),
        let Λ := matrixOfChannel C
        ∃ m : JointTable,
          HasMarginals (tomographicLaw (fun a => signedReadout Λ a 0))
            (tomographicLaw (signedReadout Λ 0)) m ∧
          xorWeight m = sampledBellLaw μ Λ ∧
          ∀ k, coefficient m (observedCycle reverse k) =
            signedReadout Λ (observedCycle reverse k).1 (observedCycle reverse k).2) ∧
    (∀ axis, axis ≠ 0 → q0 axis = μ 0 + μ axis) ∧
    ((¬ ∀ a, μ a = 1 / 4) → ∃ axis ≠ 0,
      let Λ := matrixOfChannel (calibrationWitnessChannel axis)
      let p := tomographicLaw (fun a => signedReadout Λ a 0)
      let r := tomographicLaw (signedReadout Λ 0)
      p = halfPairLaw axis ∧ r = halfPairLaw axis ∧ q0 axis ≠ 1 / 2 ∧
        ∀ reverse, ∃ k, avoidsAxis axis (observedCycle reverse k) ∧
          signedReadout Λ (observedCycle reverse k).1 (observedCycle reverse k).2 = 0 ∧
          ∀ m : JointTable, HasMarginals p r m → xorWeight m = sampledBellLaw μ Λ →
            coefficient m (observedCycle reverse k) = 2 * q0 axis - 1) := by
  let q0 := fun axis => sampledBellLaw μ (matrixOfChannel (calibrationWitnessChannel axis)) 0
  have hq (axis : Fin 4) (ht : axis ≠ 0) : q0 axis = μ 0 + μ axis := bellZero_quarter μ axis ht
  have hwitness (hn : ¬ ∀ a, μ a = 1 / 4) :
      ∃ axis ≠ 0,
        let Λ := matrixOfChannel (calibrationWitnessChannel axis)
        let p := tomographicLaw (fun a => signedReadout Λ a 0)
        let r := tomographicLaw (signedReadout Λ 0)
        p = halfPairLaw axis ∧ r = halfPairLaw axis ∧ q0 axis ≠ 1 / 2 ∧
          ∀ reverse, ∃ k, avoidsAxis axis (observedCycle reverse k) ∧
            signedReadout Λ (observedCycle reverse k).1 (observedCycle reverse k).2 = 0 ∧
            ∀ m : JointTable, HasMarginals p r m → xorWeight m = sampledBellLaw μ Λ →
              coefficient m (observedCycle reverse k) = 2 * q0 axis - 1 := by
    obtain ⟨axis, ht, hcut⟩ := exists_unbalanced_pair μ total hn
    let Λ := matrixOfChannel (calibrationWitnessChannel axis)
    have hp : tomographicLaw (fun a => signedReadout Λ a 0) = halfPairLaw axis :=
      localLaw_quarter axis ht true
    have hr : tomographicLaw (signedReadout Λ 0) = halfPairLaw axis :=
      localLaw_quarter axis ht false
    refine ⟨axis, ht, hp, hr, (hq axis ht).trans_ne hcut, ?_⟩
    intro reverse
    obtain ⟨k, havoids, _⟩ := exists_unique_cycle_avoiding_axis reverse axis ht
    let ab := observedCycle reverse k
    obtain ⟨ha, hb, hab⟩ := observed_axes_distinct reverse k
    refine ⟨k, havoids, signed_cross_quarter axis ab.1 ab.2 ht ha hb hab, ?_⟩
    intro m hm hx
    rw [hp, hr] at hm
    change coefficient m ab = 2 * sampledBellLaw μ Λ 0 - 1
    rw [← hx]
    exact coefficient_half_pair axis ht m hm ab.1 ab.2 ha hb havoids.2.2.1 havoids.2.2.2
  refine ⟨⟨?_, ?_⟩, hq, hwitness⟩
  · intro hu C reverse
    obtain ⟨m, hm, _, hc, hxor⟩ := universal_pauli_calibration C
    refine ⟨m, hm, ?_, fun k => ((hc _ _).trans (congrArg (coefficient m) (Prod.eta _))).symm⟩
    funext k
    rw [show μ = (fun _ => 1 / 4) from funext hu, sampledBellLaw_uniform]
    exact (congrFun hxor k).symm
  · intro hall
    by_contra hn
    obtain ⟨axis, _, _, _, hbad, hcycle⟩ := hwitness hn
    obtain ⟨k, _, hzero, hforced⟩ := hcycle false
    obtain ⟨m, hm, hx, hread⟩ := hall (calibrationWitnessChannel axis) false
    have heq := (hforced m hm hx).symm.trans ((hread k).trans hzero)
    exact hbad (by linarith)

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBellSampling
