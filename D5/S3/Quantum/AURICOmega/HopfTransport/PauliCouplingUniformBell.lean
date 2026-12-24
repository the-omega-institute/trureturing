/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingUniformBell
   mirror-E: none(waiver:algebraically-proved)
   anchors: []
   utility: none
   digest: One Pauli probability table for signed preparations and uniform Bell differences. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation
import D5.S3.Quantum.QuantumChannels.SicKFidelity.SicKFidelityPauliWeight

/-! # A common Pauli table from a two-qubit channel -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell

open scoped BigOperators Kronecker CStarAlgebra ComplexOrder MatrixOrder
open Matrix
open D5.S3.Quantum.FiniteDimensional (QubitMatrix qubitX qubitZ bornProbability)
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (bellProjector)
open D5.S3.Quantum.QuantumChannels.SicKFidelity.SicKFidelityPauliWeight
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal (JointTable HasMarginals xorWeight)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
  (coefficient productSign sign xor_table xorTable)
open D5.S3.QuantumBounds.CHSHWitness (bellDensity bellVector complex_sqrt_two_inv_mul_self)
open D5.S3.Quantum.QubitWitnesses (bellCoefficients)

private theorem single_trace (a b c : Fin 4) :
    (pauli1 a * pauli1 b * pauli1 a * pauli1 c).trace =
      if b = c then 2 * ((sign a b : ℤ) : ℂ) else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    norm_num [pauli1, sign, qubitX, qubitZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_two, Complex.I_mul_I]

private theorem trace_pauli_word (a b c : PauliLabel 2) :
    (pauliN 2 a * pauliN 2 b * pauliN 2 a * pauliN 2 c).trace =
      if b = c then 4 * (productSign (a 0, a 1) (b 0, b 1) : ℂ) else 0 := by
  let e := finTwoArrowEquiv (Fin 2)
  let r := Matrix.reindexAlgEquiv ℂ ℂ e
  have trace_reindex (M : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
      (r M).trace = M.trace := e.symm.sum_comp fun t => M t t
  have pauli_reindex (u : PauliLabel 2) :
      r (pauliN 2 u) = pauli1 (u 0) ⊗ₖ pauli1 (u 1) := by
    ext x y
    change (∏ t, pauli1 (u t) (e.symm x t) (e.symm y t)) = _
    rw [Fin.prod_univ_two]
    rfl
  rw [← trace_reindex, map_mul, map_mul, map_mul]
  simp only [pauli_reindex, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, single_trace]
  by_cases h₀ : b 0 = c 0 <;> by_cases h₁ : b 1 = c 1
  · have h : b = c := by funext t; fin_cases t <;> assumption
    simp [h, productSign]
    ring
  all_goals
    have h : b ≠ c := by
      intro e
      subst c
      contradiction
    simp [h₀, h₁, h]

/-- The joint Pauli table from the diagonal of the process matrix. -/
def processTable (Λ : QubitMap 2) : JointTable :=
  fun i j => realTwirlWeight Λ ((finTwoArrowEquiv (Fin 4)).symm (i, j))

private theorem process_table_probability (Λ : QubitMap 2)
    (hCP : Λ.IsCompletelyPositive) (hTP : Λ.IsTracePreserving) :
    (∀ i j, 0 ≤ processTable Λ i j) ∧ (∑ i, ∑ j, processTable Λ i j) = 1 := by
  obtain ⟨_, _, preservesTrace, positiveWeights, _⟩ :=
    pauli_process_matrix_and_fidelity_characterization 2
  constructor
  · intro i j
    exact ((positiveWeights Λ hCP).1 _).2
  · have hmass := congrArg Complex.re ((preservesTrace Λ).2 hTP).1
    rw [Complex.re_sum] at hmass
    calc
      (∑ i, ∑ j, processTable Λ i j) =
          ∑ p : Fin 4 × Fin 4, processTable Λ p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : Fin 4 × Fin 4 => processTable Λ p.1 p.2)).symm
      _ = ∑ b : PauliLabel 2, realTwirlWeight Λ b :=
        (finTwoArrowEquiv (Fin 4)).symm.sum_comp (realTwirlWeight Λ)
      _ = 1 := by simpa only [realTwirlWeight, Complex.one_re] using hmass

private def diagonalTransfer (Λ : QubitMap 2) (a : PauliLabel 2) : ℝ :=
  ((pauliN 2 a * Λ (pauliN 2 a)).trace / 4).re

private theorem diagonal_transfer_eq_coefficient (Λ : QubitMap 2) (a : PauliLabel 2) :
    diagonalTransfer Λ a = coefficient (processTable Λ) (a 0, a 1) := by
  have hexp := ((pauli_process_matrix_and_fidelity_characterization 2).1 Λ).1 (pauliN 2 a)
  rw [diagonalTransfer, hexp]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    ← Matrix.mul_assoc, trace_pauli_word, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  simp_rw [show ∀ b : PauliLabel 2,
      processMatrix Λ b b * (4 * (productSign (a 0, a 1) (b 0, b 1) : ℂ)) =
        (processMatrix Λ b b * (productSign (a 0, a 1) (b 0, b 1) : ℂ)) * 4 from
        fun b => by ring, ← Finset.sum_mul, mul_div_cancel_right₀ _ (by norm_num : (4 : ℂ) ≠ 0)]
  rw [Complex.re_sum]
  simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero]
  rw [← (finTwoArrowEquiv (Fin 4)).symm.sum_comp]
  simp only [coefficient, processTable, realTwirlWeight, pauliTwirlWeight, Fintype.sum_prod_type,
    finTwoArrowEquiv_symm_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]

private abbrev basisIndex := finTwoArrowEquiv (Fin 2)

/-- Bell labels in order I, X, Y, Z, with the singlet as label I. -/
def singletBell (u : Fin 4) : Matrix (QubitIndex 2) (QubitIndex 2) ℂ :=
  (bellProjector (![3, 1, 0, 2] u)).submatrix basisIndex basisIndex

private def bellTransition (Λ : QubitMap 2) (u v : Fin 4) : ℝ :=
  (bornProbability (Λ (singletBell u)) (singletBell v)).re

/-- Uniform Bell preparation followed by scoring the input/output XOR difference. -/
def bellDifferenceLaw (Λ : QubitMap 2) (k : Fin 4) : ℝ :=
  xorWeight (fun u v => bellTransition Λ u v / 4) k

private def singletSign (a : Fin 4) : ℂ :=
  if a = 0 then 1 else -1

private theorem bell_character_sum (a : Fin 4) :
    (∑ u : Fin 4, (sign a u : ℂ) • singletBell u) =
      singletSign a • pauliN 2 ![a, a] := by
  have hentry (x y z w : Fin 2) :
      (∑ u : Fin 4, (sign a u : ℂ) • bellProjector (![3, 1, 0, 2] u) (x, y) (z, w)) =
        singletSign a • (pauli1 a x z * pauli1 a y w) := by
    fin_cases a <;> fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;>
      norm_num [Fin.sum_univ_four, bellProjector, bellDensity, bellVector, bellCoefficients,
        Matrix.vecMulVec, complex_sqrt_two_inv_mul_self, sign, singletSign, pauli1, qubitX,
        qubitZ, Matrix.one_apply, Complex.I_mul_I, smul_eq_mul]
  ext i j
  change (∑ u : Fin 4, (sign a u : ℂ) •
    bellProjector (![3, 1, 0, 2] u) (i 0, i 1) (j 0, j 1)) =
    singletSign a • (∏ t : Fin 2, pauli1 (![a, a] t) (i t) (j t))
  rw [Fin.prod_univ_two]
  exact hentry (i 0) (i 1) (j 0) (j 1)

private theorem trace_bell_character (Λ : QubitMap 2) (a : Fin 4) :
    (∑ u : Fin 4, ∑ v : Fin 4, (sign a u : ℂ) * (sign a v : ℂ) *
      bornProbability (Λ (singletBell u)) (singletBell v)) =
      (pauliN 2 ![a, a] * Λ (pauliN 2 ![a, a])).trace := by
  let A := ∑ u : Fin 4, (sign a u : ℂ) • singletBell u
  calc
    _ = ∑ v : Fin 4, ∑ u : Fin 4, (sign a u : ℂ) * (sign a v : ℂ) *
        bornProbability (Λ (singletBell u)) (singletBell v) := Finset.sum_comm
    _ = (Λ A * A).trace := by
      simp only [A, map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, bornProbability,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by
      rw [show A = _ from bell_character_sum a, map_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        Matrix.trace_mul_comm]
      rw [show singletSign a * singletSign a = 1 from by unfold singletSign; split <;> norm_num,
        one_mul]

private theorem coefficient_xor_character (m : JointTable) (a : Fin 4) :
    coefficient m (a, a) = ∑ k, xorWeight m k * (sign a k : ℝ) := by
  fin_cases a <;>
    norm_num [coefficient, Fintype.sum_prod_type, Fin.sum_univ_four,
      productSign, sign, xorWeight, xor_table, xorTable] <;> ring

private theorem fourier_injective {p q : Fin 4 → ℝ}
    (h : ∀ a : Fin 4, (∑ k, p k * (sign a k : ℝ)) = ∑ k, q k * (sign a k : ℝ)) :
    p = q := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  norm_num [Fin.sum_univ_four, sign] at h₀ h₁ h₂ h₃
  funext k
  fin_cases k
  · change p 0 = q 0
    linarith only [h₀, h₁, h₂, h₃]
  · change p 1 = q 1
    linarith only [h₀, h₁, h₂, h₃]
  · change p 2 = q 2
    linarith only [h₀, h₁, h₂, h₃]
  · change p 3 = q 3
    linarith only [h₀, h₁, h₂, h₃]

private theorem bell_xor_character_eq_transfer (Λ : QubitMap 2) (a : Fin 4) :
    (∑ k : Fin 4, bellDifferenceLaw Λ k * (sign a k : ℝ)) =
      diagonalTransfer Λ ![a, a] := by
  unfold bellDifferenceLaw
  rw [← coefficient_xor_character]
  have h := congrArg (fun z : ℂ => (z / ((4 : ℝ) : ℂ)).re) (trace_bell_character Λ a)
  simp only [Complex.div_ofReal_re, Complex.re_sum, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, mul_zero, zero_mul, add_zero, sub_zero] at h
  change (∑ u : Fin 4 × Fin 4, (bellTransition Λ u.1 u.2 / 4) *
    (productSign (a, a) u : ℝ)) = _
  have re_div_four (z : ℂ) : (z / 4).re = z.re / 4 := by
    simpa only [Complex.ofReal_ofNat] using Complex.div_ofReal_re z 4
  simp only [Fintype.sum_prod_type, bellTransition, productSign, Int.cast_mul,
    diagonalTransfer, re_div_four]
  rw [← h]
  simp only [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem bell_xor_law_eq_process_table (Λ : QubitMap 2) :
    bellDifferenceLaw Λ = xorWeight (processTable Λ) := by
  apply fourier_injective
  intro a
  rw [bell_xor_character_eq_transfer, diagonal_transfer_eq_coefficient]
  exact coefficient_xor_character _ a

def matrixOfChannel (channel : QuantumChannel (QubitIndex 2) (QubitIndex 2)) : QubitMap 2 :=
  CStarMatrix.ofMatrixₗ.symm.toLinearMap.comp
    (channel.toCompletelyPositiveMap.toLinearMap.comp CStarMatrix.ofMatrixₗ.toLinearMap)

private theorem matrixOfChannel_apply (channel : QuantumChannel (QubitIndex 2) (QubitIndex 2))
    (A : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    matrixOfChannel channel A =
      CStarMatrix.ofMatrix.symm (channel.toCompletelyPositiveMap (CStarMatrix.ofMatrix A)) :=
  rfl

private theorem matrixOfChannel_cp (channel : QuantumChannel (QubitIndex 2) (QubitIndex 2)) :
    (matrixOfChannel channel).IsCompletelyPositive := by
  let K := krausRepresentation channel.toCompletelyPositiveMap
  have hk : matrixOfChannel channel = MatrixMap.of_kraus K.1 K.1 := by
    apply LinearMap.ext
    intro A
    rw [matrixOfChannel_apply]
    change CStarMatrix.ofMatrix.symm (channel.toCompletelyPositiveMap (CStarMatrix.ofMatrix A)) =
      ∑ k, K.1 k * A * (K.1 k).conjTranspose
    exact K.2 A
  rw [hk]
  exact MatrixMap.of_kraus_isCompletelyPositive K.1

private theorem matrixOfChannel_tp (channel : QuantumChannel (QubitIndex 2) (QubitIndex 2)) :
    (matrixOfChannel channel).IsTracePreserving := by
  intro A
  exact channel.trace_preserving (CStarMatrix.ofMatrix A)

private def inputSign (positive : Bool) : ℂ := if positive then 1 else -1

/-- A positive/negative Pauli eigenstate, or the maximally mixed spectator at axis I. -/
private def localInput (a : Fin 4) (positive : Bool) : QubitMatrix :=
  if a = 0 then (1 / 2 : ℂ) • 1
  else (1 / 2 : ℂ) • (1 + inputSign positive • pauli1 a)

private def localScore (a : Fin 4) (positive : Bool) : ℂ :=
  if a = 0 then 1 else inputSign positive

private abbrev axisLabel := (finTwoArrowEquiv (Fin 4)).symm

private def productInput (a b : Fin 4) (s t : Bool) :
    Matrix (QubitIndex 2) (QubitIndex 2) ℂ :=
  (localInput a s ⊗ₖ localInput b t).submatrix basisIndex basisIndex

/-- Independently balanced Pauli preparations with the measured product corrected by the input signs. -/
def signedReadout (Λ : QubitMap 2) (a b : Fin 4) : ℝ :=
  (((∑ s : Bool, ∑ t : Bool, (localScore a s * localScore b t) *
    bornProbability (Λ (productInput a b s t)) (pauliN 2 (axisLabel (a, b)))) / 4)).re

private theorem localInput_signed_sum (a : Fin 4) (i j : Fin 2) :
    (∑ s : Bool, localScore a s * localInput a s i j) = pauli1 a i j := by
  by_cases h : a = 0
  · subst a
    simp [localScore, localInput, pauli1, Matrix.smul_apply, smul_eq_mul]
  · simp [localScore, localInput, h, inputSign, Matrix.smul_apply, smul_eq_mul,
      Matrix.add_apply]
    ring

private theorem productInput_signed_sum (a b : Fin 4) :
    (∑ s : Bool, ∑ t : Bool, (localScore a s * localScore b t) • productInput a b s t) =
      pauliN 2 (axisLabel (a, b)) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, productInput,
    Matrix.submatrix_apply]
  change (∑ s : Bool, ∑ t : Bool, (localScore a s * localScore b t) *
    (localInput a s (i 0) (j 0) * localInput b t (i 1) (j 1))) =
      ∏ k : Fin 2, pauli1 (axisLabel (a, b) k) (i k) (j k)
  rw [Fin.prod_univ_two]
  change _ = pauli1 a (i 0) (j 0) * pauli1 b (i 1) (j 1)
  rw [← localInput_signed_sum a, ← localInput_signed_sum b]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  ring

/-- Independently balanced signed preparations read out the diagonal Pauli transfer. -/
theorem signed_readout_eq_transfer (Λ : QubitMap 2) (a b : Fin 4) :
    signedReadout Λ a b = diagonalTransfer Λ (axisLabel (a, b)) := by
  let A := pauliN 2 (axisLabel (a, b))
  have h (W : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
      (Λ W * A).trace = bornProbability (Λ W) A := rfl
  have heq : (∑ s : Bool, ∑ t : Bool, (localScore a s * localScore b t) *
      bornProbability (Λ (productInput a b s t)) A) = (A * Λ A).trace := by
    calc
      _ = (Λ (∑ s : Bool, ∑ t : Bool, (localScore a s * localScore b t) •
          productInput a b s t) * A).trace := by
        simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
          Matrix.trace_smul, smul_eq_mul, h]
      _ = _ := by
        rw [productInput_signed_sum]
        exact Matrix.trace_mul_comm _ _
  unfold signedReadout diagonalTransfer
  rw [heq]

/-- The inverse four-label Pauli transform, as used in the local diagonal calibration. -/
def tomographicLaw (f : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  (∑ a : Fin 4, f a * (sign a i : ℝ)) / 4

private theorem tomographicLaw_inverse (p : Fin 4 → ℝ) (i : Fin 4) :
    tomographicLaw (fun a => ∑ j, p j * (sign a j : ℝ)) i = p i := by
  fin_cases i <;> norm_num [tomographicLaw, Fin.sum_univ_four, sign] <;> ring

private theorem coefficient_row (m : JointTable) (a : Fin 4) :
    coefficient m (a, 0) = ∑ i, (∑ j, m i j) * (sign a i : ℝ) := by
  simp [coefficient, Fintype.sum_prod_type, productSign, sign]

private theorem coefficient_col (m : JointTable) (a : Fin 4) :
    coefficient m (0, a) = ∑ j, (∑ i, m i j) * (sign a j : ℝ) := by
  simp only [coefficient, Fintype.sum_prod_type, productSign,
    show ∀ i, sign 0 i = 1 from fun i => by simp [sign], one_mul, Finset.sum_mul]
  exact Finset.sum_comm

/-- The diagonal of the process matrix supplies a single joint table for both local
laws, every signed axis pair, and the uniform Bell difference law. -/
theorem operational_pauli_process_table
    (channel : QuantumChannel (QubitIndex 2) (QubitIndex 2)) :
    let Λ := matrixOfChannel channel
    let q := bellDifferenceLaw Λ
    let m := processTable Λ
    HasMarginals (tomographicLaw (fun a => signedReadout Λ a 0))
      (tomographicLaw (signedReadout Λ 0)) m ∧
    (∑ i, ∑ j, m i j) = 1 ∧
    (∀ a b, signedReadout Λ a b = coefficient m (a, b)) ∧
    q = xorWeight m := by
  let Λ := matrixOfChannel channel
  have hprob := process_table_probability Λ (matrixOfChannel_cp channel) (matrixOfChannel_tp channel)
  have hread (a b : Fin 4) : signedReadout Λ a b = coefficient (processTable Λ) (a, b) := by
    rw [signed_readout_eq_transfer, diagonal_transfer_eq_coefficient]
    rfl
  refine ⟨⟨hprob.1, ?_, ?_⟩, hprob.2, hread,
    bell_xor_law_eq_process_table Λ⟩
  · intro i
    change (∑ j, processTable Λ i j) = tomographicLaw (fun a => signedReadout Λ a 0) i
    simpa only [hread, coefficient_row] using
      (tomographicLaw_inverse (fun i => ∑ j, processTable Λ i j) i).symm
  · intro j
    change (∑ i, processTable Λ i j) = tomographicLaw (fun a => signedReadout Λ 0 a) j
    simpa only [hread, coefficient_col] using
      (tomographicLaw_inverse (fun j => ∑ i, processTable Λ i j) j).symm

/-- One normalized Pauli table gives both local laws, all signed axis pairs, and the Bell
difference law of the same fixed two-qubit channel. -/
theorem universal_pauli_calibration (channel : QuantumChannel (QubitIndex 2) (QubitIndex 2)) :
    let Λ := matrixOfChannel channel
    let q := bellDifferenceLaw Λ
    ∃ m : JointTable,
      HasMarginals (tomographicLaw (fun a => signedReadout Λ a 0))
        (tomographicLaw (signedReadout Λ 0)) m ∧
      (∑ i, ∑ j, m i j) = 1 ∧
      (∀ a b, signedReadout Λ a b = coefficient m (a, b)) ∧
      q = xorWeight m := by
  exact ⟨_, operational_pauli_process_table channel⟩

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell
