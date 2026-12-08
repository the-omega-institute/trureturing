/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSharpSingletGap
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSharpSingletGap
   mirror-E: none(waiver:kernel-checked-operational-bound)
   anchors: []
   utility: none
   digest: The attained sharp singlet gap above the matched local Pauli marginal cap. -/

import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingKrausUpper

/-! Omega original. -/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSharpSingletGap

open D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors
  (pauliDiagonalKraus bell_diagonal_kraus_synthesis)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors (bellEigenvalue)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell (singletBell)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingKrausUpper (kraus_matching_upper)

open Matrix Finset Complex
open scoped BigOperators Kronecker CStarAlgebra ComplexOrder MatrixOrder
open D5.S3.Quantum.FiniteDimensional (QubitMatrix qubitX qubitZ bornProbability)
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open D5.S3.Quantum.Foundation.FiniteTraceDistance (act)
open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (pauliMatrix)
open D5.S3.Quantum.QuantumChannels.SicKFidelity.SicKFidelityPauliWeight
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal (JointTable HasMarginals)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
  (coefficient sign productSign)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell
  (matrixOfChannel signedReadout tomographicLaw universal_pauli_calibration)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell (PairMatrix labelledPauli)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors (pauliWord normalizedPauliWeight)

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

private def processTable (Λ : QubitMap 2) : JointTable :=
  fun i j => realTwirlWeight Λ ((finTwoArrowEquiv (Fin 4)).symm (i, j))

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

private def inputSign (positive : Bool) : ℂ := if positive then 1 else -1

/-- A signed Pauli eigenstate, or the maximally mixed spectator at axis I. -/
private def localInput (a : Fin 4) (positive : Bool) : QubitMatrix :=
  if a = 0 then (1 / 2 : ℂ) • 1
  else (1 / 2 : ℂ) • (1 + inputSign positive • pauli1 a)

private def localScore (a : Fin 4) (positive : Bool) : ℂ :=
  if a = 0 then 1 else inputSign positive

private abbrev axisLabel := (finTwoArrowEquiv (Fin 4)).symm

private def productInput (a b : Fin 4) (s t : Bool) :
    Matrix (QubitIndex 2) (QubitIndex 2) ℂ :=
  (localInput a s ⊗ₖ localInput b t).submatrix basisIndex basisIndex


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

private theorem signed_readout_eq_transfer (Λ : QubitMap 2) (a b : Fin 4) :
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
  change (((∑ s : Bool, ∑ t : Bool, (localScore a s * localScore b t) *
    bornProbability (Λ (productInput a b s t)) A) / 4)).re = ((A * Λ A).trace / 4).re
  rw [heq]

/-- The inverse four-label Pauli transform, as used in the local diagonal calibration. -/
private theorem pauliN_hermitian (n : ℕ) (a : PauliLabel n) :
    (pauliN n a)ᴴ = pauliN n a := by
  ext x y
  simp only [conjTranspose_apply, pauliN, star_prod]
  apply prod_congr rfl
  intro i _
  generalize a i = b, x i = u, y i = v
  fin_cases b <;> fin_cases u <;> fin_cases v <;> simp [pauli1, qubitX, qubitZ]

private theorem sum_middle {α β γ M : Type*} [Fintype α] [Fintype β]
    [Fintype γ] [AddCommMonoid M] (f : α → β → γ → M) :
    (∑ a, ∑ b, ∑ c, f a b c) = ∑ c, ∑ a, ∑ b, f a b c :=
  (sum_congr rfl fun _ _ => sum_comm).trans sum_comm

set_option maxHeartbeats 800000 in
-- Expanding the Kraus action across two finite matrix sums needs more elaboration steps.
/-- The diagonal Pauli weight is a sum of squared Kraus Pauli coefficients. -/
private theorem real_twirl_weight_eq_kraus_normSq {κ : Type*} [Fintype κ] (n : ℕ)
    (K : κ → Matrix (QubitIndex n) (QubitIndex n) ℂ) (a : PauliLabel n) :
    realTwirlWeight (MatrixMap.of_kraus K K) a =
      ((4 : ℝ) ^ n)⁻¹ * ∑ k, normSq ((pauliN n a * K k).trace) := by
  let P := pauliN n a
  let Λ : QubitMap n := MatrixMap.of_kraus K K
  have hexp : processMatrix Λ a a =
      ((4 : ℂ) ^ n)⁻¹ * ∑ x, ∑ y, (P * Λ (single x y 1) * P) x y := by
    unfold processMatrix
    congr 1
    simp only [mul_apply, sum_mul, mul_assoc, P]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_middle (fun u v y => P x u * (Λ (single x y 1) u v * P v y))]
    exact sum_congr rfl fun _ _ => sum_comm
  have hs (A B : Matrix (QubitIndex n) (QubitIndex n) ℂ) (x y u v : QubitIndex n) :
      (A * single x y (1 : ℂ) * B) u v = A u x * B y v := by
    simp [mul_apply, single_apply, ite_and, ite_mul, mul_ite]
  have hstar (k : κ) : (K k)ᴴ * P = (P * K k)ᴴ := by
    rw [conjTranspose_mul, pauliN_hermitian]
  rw [realTwirlWeight, pauliTwirlWeight, hexp]
  suffices heq : (∑ x, ∑ y, (P * Λ (single x y 1) * P) x y) =
      ((∑ k, normSq ((P * K k).trace) : ℝ) : ℂ) by
    have hcast : ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) = ((4 : ℂ) ^ n)⁻¹ := by
      push_cast
      rfl
    rw [heq, ← hcast, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [Λ, MatrixMap.of_kraus, LinearMap.sum_apply, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, ← Matrix.mul_assoc,
    Matrix.mul_assoc (_ * single _ _ _), hs, hstar, conjTranspose_apply]
  rw [sum_middle, Complex.ofReal_sum]
  apply sum_congr rfl
  intro k _
  rw [sum_comm, ← Complex.mul_conj, ← Complex.star_def]
  simp [Matrix.trace, Matrix.diag, star_sum, sum_mul, mul_sum]

private theorem operational_row (Λ : QubitMap 2) (i : Fin 4) :
    tomographicLaw (fun a => signedReadout Λ a 0) i = ∑ j, processTable Λ i j := by
  have h (a : Fin 4) :
      signedReadout Λ a 0 = ∑ j, (∑ k, processTable Λ j k) * (sign a j : ℝ) := by
    rw [signed_readout_eq_transfer, diagonal_transfer_eq_coefficient]
    change coefficient (processTable Λ) (a, 0) = _
    simp [coefficient, Fintype.sum_prod_type, productSign, sign]
  simp_rw [h]
  fin_cases i <;> norm_num [tomographicLaw, Fin.sum_univ_four, sign] <;> ring

private theorem operational_col (Λ : QubitMap 2) (i : Fin 4) :
    tomographicLaw (signedReadout Λ 0) i = ∑ j, processTable Λ j i := by
  have h (a : Fin 4) :
      signedReadout Λ 0 a = ∑ j, (∑ k, processTable Λ k j) * (sign a j : ℝ) := by
    rw [signed_readout_eq_transfer, diagonal_transfer_eq_coefficient]
    change coefficient (processTable Λ) (0, a) = _
    simp only [coefficient, Fintype.sum_prod_type, productSign,
      show ∀ j, sign 0 j = 1 from fun j => by simp [sign], one_mul, Finset.sum_mul]
    exact Finset.sum_comm
  change tomographicLaw (fun a => signedReadout Λ 0 a) i = _
  simp_rw [h]
  fin_cases i <;> norm_num [tomographicLaw, Fin.sum_univ_four, sign] <;> ring

private abbrev Pair := Fin 2 × Fin 2
private abbrev e : QubitIndex 2 ≃ Pair := finTwoArrowEquiv (Fin 2)

private def indexChannel {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    [Nonempty a] [Nonempty b]
    (relabel : a ≃ b) : QuantumChannel a b where
  toCompletelyPositiveMap := CompletelyPositiveMapClass.toCompletelyPositiveLinearMap
    (CStarMatrix.reindexₐ ℂ ℂ relabel)
  trace_preserving := fun X => by
    change (∑ i : b, X (relabel.symm i) (relabel.symm i)) = ∑ i : a, X i i
    exact relabel.symm.sum_comp fun i => X i i

private def pairToArrowChannel (C : QuantumChannel Pair Pair) :
    QuantumChannel (QubitIndex 2) (QubitIndex 2) :=
  (indexChannel e.symm).comp (C.comp (indexChannel e))

private theorem pairToArrowChannel_matches (C : QuantumChannel Pair Pair)
    (A : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
    Matrix.reindexAlgEquiv ℂ ℂ e (matrixOfChannel (pairToArrowChannel C) A) =
      CStarMatrix.ofMatrix.symm (C.toCompletelyPositiveMap
        (CStarMatrix.ofMatrix (Matrix.reindexAlgEquiv ℂ ℂ e A))) := by
  let re := CStarMatrix.reindexₐ ℂ ℂ e
  apply CStarMatrix.ofMatrix.injective
  change re (re.symm (C.toCompletelyPositiveMap (re (CStarMatrix.ofMatrix A)))) =
    C.toCompletelyPositiveMap (re (CStarMatrix.ofMatrix A))
  exact re.apply_symm_apply _
private abbrev ArrowMatrix := Matrix (QubitIndex 2) (QubitIndex 2) ℂ
private abbrev re := Matrix.reindexAlgEquiv ℂ ℂ e

private theorem re_trace (X : ArrowMatrix) : (re X).trace = X.trace :=
  e.symm.sum_comp fun i => X i i

private theorem re_pauli (i j : Fin 4) :
    re (pauliN 2 (axisLabel (i, j))) = pauliWord i j := by
  have hb (a : Fin 4) : pauli1 a = labelledPauli a := by
    ext x y
    fin_cases a <;> fin_cases x <;> fin_cases y <;>
      norm_num [pauli1, labelledPauli, pauliMatrix, qubitX, qubitZ, mul_apply, one_apply,
        Fin.sum_univ_two]
  rw [pauliWord, ← hb i, ← hb j]
  ext x y
  change (∏ k : Fin 2, pauli1 (axisLabel (i, j) k) (e.symm x k) (e.symm y k)) =
    pauli1 i x.1 y.1 * pauli1 j x.2 y.2
  rw [Fin.prod_univ_two]
  rfl

private theorem re_bell (a : Fin 4) :
    re (D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell.singletBell a) =
      singletBell a := by
  ext i j
  change singletBell a (e (e.symm i)) (e (e.symm j)) =
    singletBell a i j
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem re_adjoint (M : ArrowMatrix) : re Mᴴ = (re M)ᴴ := by
  ext i j
  rfl

private theorem reindex_kraus (C : QuantumChannel Pair Pair) (K : Fin 4 → PairMatrix)
    (hK : ∀ ρ, act C ρ = ∑ s, K s * ρ * (K s)ᴴ) :
    matrixOfChannel (pairToArrowChannel C) =
      MatrixMap.of_kraus (fun s => re.symm (K s)) (fun s => re.symm (K s)) := by
  apply LinearMap.ext
  intro X
  apply re.injective
  rw [pairToArrowChannel_matches]
  change act C (re X) = re (MatrixMap.of_kraus (fun s => re.symm (K s))
    (fun s => re.symm (K s)) X)
  rw [hK]
  change (∑ s, K s * re X * (K s)ᴴ) =
    re (∑ s, re.symm (K s) * X * (re.symm (K s))ᴴ)
  simp only [map_sum, map_mul, re_adjoint, AlgEquiv.apply_symm_apply]

private theorem kraus_weights {κ : Type*} [Fintype κ] (Λ : QubitMap 2)
    (K : κ → ArrowMatrix) (hK : Λ = MatrixMap.of_kraus K K) (i j : Fin 4) :
    processTable Λ i j = ∑ k, normalizedPauliWeight (re (K k)) i j := by
  unfold processTable
  rw [hK, real_twirl_weight_eq_kraus_normSq]
  have htrace (s : κ) : (pauliN 2 (axisLabel (i, j)) * K s).trace =
      (pauliWord i j * re (K s)).trace := by
    rw [← re_trace, map_mul, re_pauli]
  simp only [axisLabel] at htrace
  simp_rw [htrace]
  unfold normalizedPauliWeight
  simp_rw [Complex.normSq_div]
  norm_num [Complex.normSq_ofReal, Complex.normSq_natCast, ← Finset.sum_div,
    div_eq_mul_inv, mul_comm]
  rw [Finset.mul_sum]

def leftLaw (Λ : QubitMap 2) (i : Fin 4) : ℝ :=
  tomographicLaw (fun a => signedReadout Λ a 0) i

def rightLaw (Λ : QubitMap 2) (i : Fin 4) : ℝ :=
  tomographicLaw (signedReadout Λ 0) i

private theorem leftLaw_eq_row (Λ : QubitMap 2) (i : Fin 4) :
    leftLaw Λ i = ∑ j, processTable Λ i j :=
  operational_row Λ i

private theorem rightLaw_eq_col (Λ : QubitMap 2) (i : Fin 4) :
    rightLaw Λ i = ∑ j, processTable Λ j i :=
  operational_col Λ i

def singletScore (Λ : QubitMap 2) (t : Fin 4) : ℝ :=
  (bornProbability
    (Λ (D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell.singletBell 0))
    (D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell.singletBell t)).re

private theorem singletScore_re (C : QuantumChannel Pair Pair) (t : Fin 4) :
    singletScore (matrixOfChannel (pairToArrowChannel C)) t =
      (bornProbability (act C (singletBell 0))
        (singletBell t)).re := by
  unfold singletScore bornProbability
  rw [← re_trace, map_mul, pairToArrowChannel_matches, re_bell, re_bell]
  rfl

/-- Sharp marginal cap on a single XOR probability. -/
def matchingCap (p r : Fin 4 → ℝ) (t : Fin 4) : ℝ :=
  ∑ i, min (p i) (r (i ^^^ t))

private theorem matchingCap_le_cut (p r : Fin 4 → ℝ) (t : Fin 4) (hr : (∑ j, r j) = 1) :
    matchingCap p r t ≤ p 0 + 1 - r t := by
  have hz : (0 : Fin 4) ^^^ t = t := by fin_cases t <;> decide
  have hi : ∀ i : Fin 4, (i ^^^ t) ^^^ t = i := by
    fin_cases t <;> decide
  let E := Function.Involutive.toPerm (fun i : Fin 4 => i ^^^ t) hi
  calc
    _ ≤ ∑ i : Fin 4, (r (i ^^^ t) + if i = 0 then p 0 - r t else 0) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = 0
      · subst i
        rw [hz, ite_eq_left rfl]
        linarith only [min_le_left (p 0) (r t)]
      · rw [ite_eq_right h, add_zero]
        exact min_le_right _ _
    _ = _ := by
      rw [Finset.sum_add_distrib, show (∑ i : Fin 4, r (i ^^^ t)) = ∑ j, r j from
        Equiv.sum_comp E r, hr, Finset.sum_ite_eq']
      simp
      ring

/-- An actual canonical CPTP channel reaches the singleton radical lower bound
against the cap for its exact measured signed local laws. -/
private theorem canonical_matching_data (channel : QuantumChannel (QubitIndex 2) (QubitIndex 2)) :
    let Λ := matrixOfChannel channel
    ∃ K : (QubitIndex 2 × QubitIndex 2) → PairMatrix,
      let weights : JointTable := fun i j => ∑ k,
        Complex.normSq ((pauliWord i j * K k).trace / 4)
      (∑ k, (K k)ᴴ * K k) = 1 ∧
      D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal.HasMarginals
        (leftLaw Λ) (rightLaw Λ) weights ∧
      (∑ i, ∑ j, weights i j) = 1 ∧
      ∀ t, singletScore Λ t =
        ∑ k, (bornProbability
          (K k * singletBell 0 * (K k)ᴴ)
          (singletBell t)).re := by
  let Λ := matrixOfChannel channel
  let rep := D5.S3.Quantum.Foundation.FiniteKrausChannel.krausRepresentation
    channel.toCompletelyPositiveMap
  let K (k : QubitIndex 2 × QubitIndex 2) := re (rep.1 k)
  have hact (M : ArrowMatrix) : Λ M = ∑ k, rep.1 k * M * (rep.1 k)ᴴ := rep.2 M
  have hm : Λ = MatrixMap.of_kraus rep.1 rep.1 := by
    ext M : 1
    exact hact M
  have htp (M : ArrowMatrix) : (Λ M).trace = M.trace :=
    channel.trace_preserving (CStarMatrix.ofMatrix M)
  have harrow : (∑ k, (rep.1 k)ᴴ * rep.1 k) = (1 : ArrowMatrix) := by
    apply Matrix.ext_iff_trace_mul_right.2
    intro M
    have heq := htp M
    rw [hact, Matrix.trace_sum] at heq
    rw [Matrix.sum_mul, Matrix.trace_sum, one_mul, ← heq]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm ((rep.1 k)ᴴ)]
  have hpair : (∑ k, (K k)ᴴ * K k) = 1 := by
    have heq := congrArg re harrow
    simpa only [map_sum, map_mul, map_one, re_adjoint, K] using heq
  let w : JointTable := fun i j => ∑ k, Complex.normSq ((pauliWord i j * K k).trace / 4)
  have hweights (i j : Fin 4) : processTable Λ i j = w i j :=
    kraus_weights Λ rep.1 hm i j
  have hmass : (∑ i, ∑ j, w i j) = 1 := by
    simp_rw [← hweights, ← leftLaw_eq_row]
    obtain ⟨m, hml, hm, _, _⟩ :=
      universal_pauli_calibration channel
    have he (i : Fin 4) : (∑ j, m i j) = leftLaw Λ i := hml.2.1 i
    simp_rw [← he]
    exact hm
  refine ⟨K, hpair, ⟨fun i j => Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _),
    fun i => ?_, fun j => ?_⟩, hmass, ?_⟩
  · change (∑ j, w i j) = leftLaw Λ i
    simp_rw [← hweights]
    exact (leftLaw_eq_row Λ i).symm
  · change (∑ i, w i j) = rightLaw Λ j
    simp_rw [← hweights]
    exact (rightLaw_eq_col Λ j).symm
  · intro t
    unfold singletScore bornProbability
    rw [← re_trace, map_mul, hact]
    simp only [map_sum, map_mul, re_adjoint, re_bell, K,
      Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]


private theorem pair_kraus_calibrations (K : Fin 4 → PairMatrix)
    (hTP : (∑ k, (K k)ᴴ * K k) = 1) :
    ∃ C : QuantumChannel (QubitIndex 2) (QubitIndex 2),
      let Λ := matrixOfChannel C
      (∀ i, leftLaw Λ i = ∑ j, ∑ k, normalizedPauliWeight (K k) i j) ∧
      (∀ j, rightLaw Λ j = ∑ i, ∑ k, normalizedPauliWeight (K k) i j) ∧
      (∑ j, rightLaw Λ j) = 1 ∧
      ∀ t, singletScore Λ t = ∑ k, (bornProbability
        (K k * singletBell 0 * (K k)ᴴ)
        (singletBell t)).re := by
  obtain ⟨C, hC⟩ := finite_kraus_quantum_channel K hTP
  let Ch := pairToArrowChannel C
  let Λ := matrixOfChannel Ch
  let A := fun k => re.symm (K k)
  have hmatrix : Λ = MatrixMap.of_kraus A A := reindex_kraus C K hC
  have hweights (i j : Fin 4) :
      processTable Λ i j = ∑ k, normalizedPauliWeight (K k) i j := by
    simpa only [A, AlgEquiv.apply_symm_apply] using kraus_weights Λ A hmatrix i j
  refine ⟨Ch, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (leftLaw_eq_row Λ i).trans (Finset.sum_congr rfl (fun j _ => hweights i j))
  · intro j
    exact (rightLaw_eq_col Λ j).trans (Finset.sum_congr rfl (fun i _ => hweights i j))
  · let ⟨m, hm, hsum, _, _⟩ :=
      universal_pauli_calibration Ch
    calc
      (∑ j, rightLaw Λ j) = ∑ j, ∑ i, m i j :=
        Finset.sum_congr rfl fun j _ => (hm.2.2 j).symm
      _ = 1 := Finset.sum_comm.trans hsum
  · intro t
    have hact (M : PairMatrix) : act C M = ∑ k, K k * M * (K k)ᴴ := hC M
    change singletScore Λ t = _
    rw [singletScore_re C t, hact, bornProbability,
      Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
    rfl


open D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound (sharp_matching_scalar)

section Attainment

private theorem zero_xor : ∀ a : Fin 4, (0 : Fin 4) ^^^ a = a := by decide
private theorem xor_self : ∀ a : Fin 4, a ^^^ a = 0 := by decide
private theorem xor_right_zero : ∀ a : Fin 4, a ^^^ (0 : Fin 4) = a := by decide

/-- Branch zero carries the target transition. The other branches pair the
singlet with their own Bell label and share the remaining amplitude. -/
private def attainingProfile (a b c : ℝ) (branch label : Fin 4) : ℝ :=
  if branch = 0 then
    if label = 0 then Real.sqrt (1 - 3 * a ^ 2) else 0
  else if label = 0 then a else if label = branch then b else c

private theorem xor_cancel_right : ∀ a b t : Fin 4, a ^^^ t = b ^^^ t → a = b := by decide

private def attainingLeft (t k : Fin 4) : Fin 4 := if k = 0 then t else k
private def attainingRight (t k : Fin 4) : Fin 4 := if k = 0 then 0 else t

private theorem attaining_shift (t k : Fin 4) :
    attainingLeft t k ^^^ attainingRight t k = k ^^^ t := by
  by_cases hk : k = 0
  · subst k
    simp [attainingLeft, attainingRight, zero_xor]
  · simp [attainingLeft, attainingRight, hk]

private theorem attaining_profile_budget (a b c : ℝ) (ha : 3 * a ^ 2 ≤ 1)
    (hbc : b ^ 2 + 2 * c ^ 2 = 1) (x : Fin 4) :
    ∑ k : Fin 4, (attainingProfile a b c k x)^2 = 1 := by
  have hs := Real.sq_sqrt (sub_nonneg.mpr ha)
  rw [Fin.sum_univ_four]
  fin_cases x <;> norm_num [attainingProfile] <;> nlinarith

private theorem attaining_profile_mean (a b c : ℝ) (k : Fin 4) (hk : k ≠ 0) :
    (∑ x : Fin 4, (attainingProfile a b c k x : ℂ)) = ((a + b + 2 * c : ℝ) : ℂ) := by
  fin_cases k
  · exact (hk rfl).elim
  all_goals
    norm_num [Fin.sum_univ_four, attainingProfile]
    ring

private theorem attaining_profile_character (a b c : ℝ) (k : Fin 4) (hk : k ≠ 0) :
    (∑ x : Fin 4, bellEigenvalue k x * (attainingProfile a b c k x : ℂ)) =
      -((a + b - 2 * c : ℝ) : ℂ) := by
  fin_cases k
  · exact (hk rfl).elim
  all_goals
    norm_num [Fin.sum_univ_four, attainingProfile, bellEigenvalue, sign]
    ring

private theorem normSq_real_quarter (x : ℝ) : Complex.normSq ((x : ℂ) / 4) = x ^ 2 / 16 := by
  rw [show (x : ℂ) / 4 = ((x / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.normSq_ofReal]
  ring

/-- A four-operator trace-preserving family attains the gap against the
singleton cut. The output uses the actual Kraus Born probabilities and Pauli weights. -/
private theorem exists_attaining_matching_kraus (t : Fin 4) :
    ∃ K : Fin 4 → PairMatrix, (∑ s, (K s)ᴴ * K s) = 1 ∧
      (∑ s, (bornProbability (K s * singletBell 0 * (K s)ᴴ) (singletBell t)).re) -
        (1 + (∑ j, ∑ s, normalizedPauliWeight (K s) 0 j) -
          (∑ i, ∑ s, normalizedPauliWeight (K s) i t)) = 3 * (1 + Real.sqrt 129) / 64 := by
  obtain ⟨a, b, c, _, _, _, ha, hbc, hgain⟩ :=
    (sharp_matching_scalar (0, 0, 0) (by norm_num)).2
  let K (k : Fin 4) := pauliDiagonalKraus (attainingLeft t k) (attainingRight t k)
    (attainingProfile a b c k)
  obtain ⟨hTP, hBorn, hWeight⟩ := bell_diagonal_kraus_synthesis (attainingLeft t)
    (attainingRight t) 0 t (attainingProfile a b c) (attaining_profile_budget a b c ha hbc)
  refine ⟨K, hTP, ?_⟩
  have hscore :
      (∑ k, (bornProbability (K k * singletBell 0 * (K k)ᴴ) (singletBell t)).re) =
        1 - 3 * a ^ 2 := by
    have h := congrArg Complex.re hBorn
    change (∑ k, bornProbability (K k * singletBell 0 * (K k)ᴴ) (singletBell t)).re = _ at h
    rw [Complex.re_sum] at h
    rw [h]
    simp_rw [attaining_shift, zero_xor]
    rw [Finset.sum_eq_single 0]
    · simp only [zero_xor, ite_true, attainingProfile, Complex.ofReal_re,
        Real.sq_sqrt (sub_nonneg.mpr ha)]
    · intro k _ hk
      have hn : t ≠ k ^^^ t := fun hl =>
        hk (xor_cancel_right k 0 t (hl.symm.trans (zero_xor t).symm))
      simp [hn]
    · simp
  let w (s x y : Fin 4) := normalizedPauliWeight (K s) x y
  have hoff (s x y : Fin 4) (hn : s ^^^ t ≠ x ^^^ y) : w s x y = 0 := by
    simpa only [attaining_shift, ite_eq_right hn] using hWeight s x y
  have hcol (s : Fin 4) : (∑ i, w s i t) = w s s t := by
    apply Finset.sum_eq_single s
    · intro i _ hi
      exact hoff s i t (fun h => hi (xor_cancel_right _ _ _ h).symm)
    · simp
  have hrow (s : Fin 4) : (∑ j, w s 0 j) = w s 0 (s ^^^ t) := by
    apply Finset.sum_eq_single (s ^^^ t)
    · intro j _ hj
      apply hoff
      simpa only [zero_xor] using Ne.symm hj
    · simp
  have hterm (s : Fin 4) : w s s t - w s 0 (s ^^^ t) =
      if s = 0 then 0 else c * (a + b) / 2 := by
    split_ifs with hs
    · subst s
      rw [zero_xor, sub_self]
    · change normalizedPauliWeight (K s) s t -
        normalizedPauliWeight (K s) 0 (s ^^^ t) = _
      rw [hWeight s s t, hWeight s 0 (s ^^^ t)]
      simp only [zero_xor, attainingLeft, attainingRight, hs, ite_false, xor_self,
        xor_right_zero, ite_true]
      simp_rw [show ∀ x, bellEigenvalue 0 x = 1 from fun x => by simp [bellEigenvalue], one_mul]
      rw [attaining_profile_mean a b c s hs, attaining_profile_character a b c s hs,
        neg_div, Complex.normSq_neg, normSq_real_quarter, normSq_real_quarter]
      ring
  have hmarginal : (∑ i, ∑ k, w k i t) - (∑ j, ∑ k, w k 0 j) = 3 * c * (a + b) / 2 := by
    rw [Finset.sum_comm (f := fun i k => w k i t), Finset.sum_comm (f := fun j k => w k 0 j)]
    simp_rw [hcol, hrow]
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm]
    norm_num [Fin.sum_univ_four]
    ring
  rw [hscore]
  change (1 - 3 * a ^ 2) - (1 + (∑ j, ∑ s, w s 0 j) - (∑ i, ∑ s, w s i t)) = _
  nlinarith only [hmarginal, hgain]

end Attainment


/-- The largest singlet calibration gap over actual two-qubit CPTP maps.
The upper bound applies to the supplied channel, and a channel attains it. -/
theorem sharp_singlet_matching_gap
    (t : Fin 4) (channel : QuantumChannel (QubitIndex 2) (QubitIndex 2)) (ht : t ≠ 0) :
    let Λ := matrixOfChannel channel
    let excess := singletScore Λ t - matchingCap (leftLaw Λ) (rightLaw Λ) t
    let bound := 3 * (1 + Real.sqrt 129) / 64
    excess ≤ bound ∧ ∃ attaining : QuantumChannel (QubitIndex 2) (QubitIndex 2),
      let Φ := matrixOfChannel attaining
      singletScore Φ t - matchingCap (leftLaw Φ) (rightLaw Φ) t = bound := by
  have hUpper (C : QuantumChannel (QubitIndex 2) (QubitIndex 2)) :
      let Λ := matrixOfChannel C
      singletScore Λ t - matchingCap (leftLaw Λ) (rightLaw Λ) t ≤
        3 * (1 + Real.sqrt 129) / 64 := by
    dsimp only
    obtain ⟨K, hTP, hmarg, _, hscore⟩ := canonical_matching_data C
    rw [hscore t]
    exact kraus_matching_upper _ _ t K hTP hmarg
  obtain ⟨K, hTP, hgap⟩ := exists_attaining_matching_kraus t
  obtain ⟨C, hleft, hright, hmass, hscore⟩ := pair_kraus_calibrations K hTP
  let Φ := matrixOfChannel C
  have hcap := matchingCap_le_cut (leftLaw Φ) (rightLaw Φ) t hmass
  have hcut :
      singletScore Φ t - (1 + leftLaw Φ 0 - rightLaw Φ t) =
        3 * (1 + Real.sqrt 129) / 64 := by
    rw [hscore t, hleft 0, hright t]
    exact hgap
  refine ⟨hUpper channel, ⟨C, le_antisymm (hUpper C) ?_⟩⟩
  change 3 * (1 + Real.sqrt 129) / 64 ≤
    singletScore Φ t - matchingCap (leftLaw Φ) (rightLaw Φ) t
  have _ := ht
  linarith only [hcap, hcut]

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSharpSingletGap
