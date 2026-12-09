/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliBellKrausSectors
   mirror-E: none(waiver:kernel-checked-bell-operator-identities)
   anchors: []
   utility: none
   digest: Bell XOR sectors preserve Kraus completeness, Born transfers, and Pauli weights. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
import D5.S3.Quantum.PureState.PureStateHandshake

/-! # Bell displacement sectors of finite Kraus families

Omega original.
-/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors

open Matrix
open scoped BigOperators Kronecker
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
  (OneQubitMatrix QubitPair PairMatrix labelledPauli singletBell leftPauli rightPauli)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
  (sign xor_table xorTable)
open D5.S3.Quantum.FiniteDimensional (bornProbability qubitX qubitZ)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (pauliMatrix)
open D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (bellProjector)
open D5.S3.Quantum.PureState.PureStateHandshake (rankOneDensity pure_state_handshake)
open D5.S3.QuantumBounds.CHSHWitness (bellDensity bellVector complex_sqrt_two_inv_mul_self)
open D5.S3.Quantum.QubitWitnesses (bellCoefficients)

private theorem xor_zero : ∀ a : Fin 4, a ^^^ (0 : Fin 4) = a := by decide

set_option maxHeartbeats 1200000 in
private theorem rightPauli_mul_singletBell (axis input : Fin 4) (ht : axis ≠ 0) :
    rightPauli axis * singletBell input =
      (-(sign axis input : ℂ)) • (leftPauli axis * singletBell input) := by
  fin_cases axis
  · exact (ht rfl).elim
  all_goals
    ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
    fin_cases input <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      norm_num [singletBell, bellProjector, bellDensity, bellVector, bellCoefficients,
        Matrix.vecMulVec, complex_sqrt_two_inv_mul_self, labelledPauli, pauliMatrix,
        qubitX, qubitZ, Matrix.kronecker_apply, Matrix.mul_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, sign, Complex.I_mul_I]

set_option maxHeartbeats 1200000 in
private theorem leftPauli_conjugates_singletBell (axis input : Fin 4) :
    leftPauli axis * singletBell input * leftPauli axis = singletBell (input ^^^ axis) := by
  have hi : Complex.I * (1 / 2 : ℂ) * Complex.I = -(1 / 2) := by
    calc
      _ = (1 / 2 : ℂ) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I, mul_neg_one]
  ext ⟨i₁,i₂⟩ ⟨j₁,j₂⟩
  fin_cases axis <;> fin_cases input <;> fin_cases i₁ <;> fin_cases i₂ <;>
    fin_cases j₁ <;> fin_cases j₂ <;>
      norm_num [singletBell, bellProjector, bellDensity, bellVector, bellCoefficients,
        Matrix.vecMulVec, complex_sqrt_two_inv_mul_self, labelledPauli, pauliMatrix,
        qubitX, qubitZ, Matrix.kronecker_apply, Matrix.mul_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, xor_table, xorTable, Complex.I_mul_I, hi]

/-- Keep precisely the Bell blocks with input-output XOR displacement d. -/
def bellShift (K : PairMatrix) (d : Fin 4) : PairMatrix :=
  ∑ a, singletBell (a ^^^ d) * K * singletBell a

private theorem xor_injective : ∀ a b d : Fin 4, a ^^^ d = b ^^^ d → a = b := by decide

private theorem xor_assoc : ∀ a i j : Fin 4, a ^^^ j ^^^ i = a ^^^ (i ^^^ j) := by decide

private theorem xor_solve : ∀ a d e : Fin 4, a ^^^ d = a ^^^ e → d = e := by decide

private theorem xor_inv : ∀ a d : Fin 4, (a ^^^ d) ^^^ d = a := by decide

private theorem xor_inv_left : ∀ a d : Fin 4, a ^^^ (a ^^^ d) = d := by decide

private theorem bell_adjoint (a : Fin 4) : (singletBell a)ᴴ = singletBell a := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [singletBell, bellProjector, bellDensity, bellVector, bellCoefficients,
      vecMulVec, complex_sqrt_two_inv_mul_self, conjTranspose_apply]

set_option maxHeartbeats 1000000 in
private theorem bell_mul (a b : Fin 4) :
    singletBell a * singletBell b = if a = b then singletBell a else 0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [singletBell, bellProjector, bellDensity, bellVector, bellCoefficients, vecMulVec,
      complex_sqrt_two_inv_mul_self, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem bell_sq (a : Fin 4) : singletBell a * singletBell a = singletBell a := by
  simp [bell_mul]

private theorem bell_complete : (∑ a, singletBell a) = 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [singletBell, bellProjector, bellDensity, bellVector, bellCoefficients,
      vecMulVec, complex_sqrt_two_inv_mul_self, Fin.sum_univ_four, Matrix.one_apply]

private theorem bellShift_mul_projector (K : PairMatrix) (d a : Fin 4) :
    bellShift K d * singletBell a = singletBell (a ^^^ d) * K * singletBell a := by
  unfold bellShift
  rw [Matrix.sum_mul, Finset.sum_eq_single a]
  · rw [Matrix.mul_assoc, bell_sq]
  · intro b _ hb
    simp [Matrix.mul_assoc, bell_mul, hb]
  · simp

private theorem projector_mul_bellShift (K : PairMatrix) (d a : Fin 4) :
    singletBell (a ^^^ d) * bellShift K d = singletBell (a ^^^ d) * K * singletBell a := by
  unfold bellShift
  rw [Matrix.mul_sum, Finset.sum_eq_single a]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, bell_sq]
  · intro b _ hb
    have hn : a ^^^ d ≠ b ^^^ d := fun h => hb (xor_injective _ _ _ h).symm
    simp [← Matrix.mul_assoc, bell_mul, hn]
  · simp

private theorem bellShift_block (K : PairMatrix) (d a b : Fin 4) :
    singletBell b * (bellShift K d * singletBell a) =
      if b = a ^^^ d then singletBell b * K * singletBell a else 0 := by
  rw [bellShift_mul_projector]
  simp only [← Matrix.mul_assoc, bell_mul]
  split <;> simp_all

private theorem projector_mul_shift_gram (K : PairMatrix) (d a : Fin 4) :
    singletBell a * ((bellShift K d)ᴴ * bellShift K d) =
      singletBell a * Kᴴ * singletBell (a ^^^ d) * K * singletBell a := by
  have h := congrArg Matrix.conjTranspose (bellShift_mul_projector K d a)
  simp only [conjTranspose_mul, bell_adjoint] at h
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc Kᴴ,
    projector_mul_bellShift]
  simp only [Matrix.mul_assoc]

/-- The Gram sum after splitting is the Bell-diagonal compression of the original Gram. -/
private theorem bellShift_gram_sum (K : PairMatrix) :
    (∑ d, (bellShift K d)ᴴ * bellShift K d) =
      ∑ a, singletBell a * (Kᴴ * K) * singletBell a := by
  calc
    _ = (∑ a, singletBell a) * (∑ d, (bellShift K d)ᴴ * bellShift K d) := by
      rw [bell_complete, one_mul]
    _ = ∑ a, ∑ d, singletBell a * ((bellShift K d)ᴴ * bellShift K d) := by
      simp only [Matrix.sum_mul, Matrix.mul_sum]
      exact Finset.sum_comm
    _ = _ := by
      simp_rw [projector_mul_shift_gram, Matrix.mul_assoc, ← Matrix.mul_sum, ← Matrix.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      have hs : (∑ d, singletBell (a ^^^ d)) = 1 := by
        rw [show (∑ d, singletBell (a ^^^ d)) = ∑ d, singletBell d from
          Equiv.sum_comp (Function.Involutive.toPerm
            (fun d : Fin 4 => a ^^^ d) (xor_inv_left a)) singletBell, bell_complete]
      rw [hs, one_mul]

/-- Splitting every Kraus operator by Bell displacement preserves trace preservation. -/
private theorem bellShift_complete_kraus {ι : Type*} [Fintype ι] (K : ι → PairMatrix)
    (hK : (∑ s, (K s)ᴴ * K s) = 1) :
    (∑ s, ∑ d, (bellShift (K s) d)ᴴ * bellShift (K s) d) = 1 := by
  simp_rw [bellShift_gram_sum]
  rw [Finset.sum_comm]
  simp_rw [← Matrix.sum_mul, ← Matrix.mul_sum, hK, mul_one, bell_sq]
  exact bell_complete

private theorem born_trace_block (K : PairMatrix) (a b : Fin 4) :
    bornProbability (K * singletBell a * Kᴴ) (singletBell b) =
      ((singletBell b * (K * singletBell a)) *
        (singletBell b * (K * singletBell a))ᴴ).trace := by
  unfold bornProbability
  rw [conjTranspose_mul, conjTranspose_mul, bell_adjoint, bell_adjoint]
  have e :
      singletBell b * (K * singletBell a) * (singletBell a * Kᴴ * singletBell b) =
        singletBell b * ((K * singletBell a * Kᴴ) * singletBell b) := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (singletBell a) (singletBell a), bell_sq]
  rw [e, Matrix.trace_mul_cycle', Matrix.mul_assoc, ← Matrix.mul_assoc (singletBell b),
    bell_sq, Matrix.trace_mul_comm (singletBell b)]
  simp only [Matrix.mul_assoc]

/-- The target Bell Born transition survives in its single displacement sector. -/
private theorem bellShift_born (K : PairMatrix) (d a b : Fin 4) :
    bornProbability (bellShift K d * singletBell a * (bellShift K d)ᴴ) (singletBell b) =
      if b = a ^^^ d then bornProbability (K * singletBell a * Kᴴ) (singletBell b) else 0 := by
  rw [born_trace_block, bellShift_block]
  split_ifs
  · simpa only [Matrix.mul_assoc] using (born_trace_block K a b).symm
  · simp

private theorem labelledPauli_square (a : Fin 4) : labelledPauli a * labelledPauli a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [labelledPauli, pauliMatrix, qubitX, qubitZ, mul_apply, one_apply,
      Fin.sum_univ_two, Complex.I_mul_I]

private theorem left_sq (axis : Fin 4) : leftPauli axis * leftPauli axis = 1 := by
  rw [← mul_kronecker_mul, mul_one, labelledPauli_square, one_kronecker_one]

private theorem left_move (axis a : Fin 4) :
    leftPauli axis * singletBell a = singletBell (a ^^^ axis) * leftPauli axis := by
  rw [← leftPauli_conjugates_singletBell,
    Matrix.mul_assoc _ (leftPauli axis) _, left_sq, mul_one]

private theorem right_supported (axis a : Fin 4) :
    singletBell (a ^^^ axis) * (rightPauli axis * singletBell a) =
      rightPauli axis * singletBell a := by
  by_cases h : axis = 0
  · subst axis
    rw [xor_zero]
    change singletBell a * ((1 : OneQubitMatrix) ⊗ₖ (1 : OneQubitMatrix) * singletBell a) =
      (1 : OneQubitMatrix) ⊗ₖ (1 : OneQubitMatrix) * singletBell a
    rw [one_kronecker_one, one_mul, bell_sq]
  · rw [rightPauli_mul_singletBell axis a h, Matrix.mul_smul, left_move axis a,
      ← Matrix.mul_assoc, bell_sq]

/-- The ordinary Hermitian tensor Pauli word. -/
def pauliWord (i j : Fin 4) : PairMatrix := labelledPauli i ⊗ₖ labelledPauli j

private theorem pauliWord_mul_projector (i j a : Fin 4) :
    singletBell (a ^^^ (i ^^^ j)) * (pauliWord i j * singletBell a) =
      pauliWord i j * singletBell a := by
  have hword : pauliWord i j = leftPauli i * rightPauli j := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
    rfl
  rw [hword]
  simp only [Matrix.mul_assoc]
  conv in leftPauli i * (rightPauli j * singletBell a) =>
    rw [← right_supported j a]
  conv_rhs =>
    rw [← right_supported j a]
  rw [← Matrix.mul_assoc (leftPauli i), left_move, xor_assoc]
  simp only [← Matrix.mul_assoc, bell_sq]

private theorem bellShift_pauliWord (i j d : Fin 4) :
    bellShift (pauliWord i j) d = if d = i ^^^ j then pauliWord i j else 0 := by
  unfold bellShift
  by_cases h : d = i ^^^ j
  · subst d
    rw [ite_eq_left rfl]
    simp_rw [Matrix.mul_assoc, pauliWord_mul_projector, ← Matrix.mul_sum, bell_complete, mul_one]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro a _
    have ht : a ^^^ d ≠ a ^^^ (i ^^^ j) := fun he => h (xor_solve _ _ _ he)
    rw [Matrix.mul_assoc, ← pauliWord_mul_projector i j a, ← Matrix.mul_assoc, bell_mul,
      ite_eq_right ht, zero_mul]

private theorem trace_bellShift_dual (A K : PairMatrix) (d : Fin 4) :
    (A * bellShift K d).trace = (bellShift A d * K).trace := by
  unfold bellShift
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
  calc
    _ = ∑ a, ((singletBell a * A * singletBell (a ^^^ d)) * K).trace := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = (A * singletBell (a ^^^ d) * K * singletBell a).trace := by
          simp only [Matrix.mul_assoc]
        _ = (singletBell a * (A * singletBell (a ^^^ d) * K)).trace :=
          Matrix.trace_mul_comm _ _
        _ = _ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      let e := Function.Involutive.toPerm (fun a : Fin 4 => a ^^^ d) (fun a => xor_inv a d)
      let f := fun a : Fin 4 => (singletBell (a ^^^ d) * A * singletBell a * K).trace
      calc
        _ = ∑ a : Fin 4, f (e a) := by
          apply Finset.sum_congr rfl
          intro a _
          change _ = (singletBell ((a ^^^ d) ^^^ d) * A * singletBell (a ^^^ d) * K).trace
          rw [xor_inv]
        _ = _ := Equiv.sum_comp e f

/-- A Pauli word has its original coefficient in its own displacement sector. -/
private theorem bellShift_pauli_trace (K : PairMatrix) (i j d : Fin 4) :
    (pauliWord i j * bellShift K d).trace =
      if d = i ^^^ j then (pauliWord i j * K).trace else 0 := by
  rw [trace_bellShift_dual, bellShift_pauliWord]
  split <;> simp

private def singletBellKet (a : Fin 4) (i : QubitPair) : ℂ :=
  (Real.sqrt 2 : ℂ)⁻¹ *
    (![!![0, 1; -1, 0], !![1, 0; 0, -1], !![1, 0; 0, 1], !![0, 1; 1, 0]] :
      Fin 4 → OneQubitMatrix) a i.1 i.2

private theorem singletBellKet_norm (a : Fin 4) :
    star (singletBellKet a) ⬝ᵥ singletBellKet a = 1 := by
  fin_cases a <;>
    norm_num [singletBellKet, dotProduct, Pi.star_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, complex_sqrt_two_inv_mul_self]

private theorem singletBell_eq_density (a : Fin 4) :
    singletBell a = rankOneDensity (singletBellKet a) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [singletBell, bellProjector, bellDensity, bellVector, bellCoefficients,
      rankOneDensity, vecMulVec, singletBellKet, complex_sqrt_two_inv_mul_self]

private theorem bell_trace (a : Fin 4) : (singletBell a).trace = 1 := by
  rw [singletBell_eq_density]
  change (vecMulVec (singletBellKet a) (star (singletBellKet a))).trace = 1
  rw [Matrix.trace_vecMulVec, dotProduct_comm]
  exact singletBellKet_norm a

private theorem bell_sandwich (a : Fin 4) (M : PairMatrix) :
    singletBell a * M * singletBell a = (M * singletBell a).trace • singletBell a := by
  rw [singletBell_eq_density]
  obtain ⟨_, hs, ht⟩ := pure_state_handshake (singletBellKet a) (singletBellKet_norm a) M
  rw [hs, ht]

private theorem pauliWord_adjoint (i j : Fin 4) :
    (pauliWord i j)ᴴ = pauliWord i j := by
  have h (a : Fin 4) : (labelledPauli a)ᴴ = labelledPauli a := by
    ext x y
    fin_cases a <;> fin_cases x <;> fin_cases y <;>
      norm_num [labelledPauli, pauliMatrix, qubitX, qubitZ, conjTranspose_apply, one_apply]
  simp only [pauliWord, conjTranspose_kronecker, h]

private theorem pauliWord_square (i j : Fin 4) :
    pauliWord i j * pauliWord i j = 1 := by
  simp only [pauliWord, ← mul_kronecker_mul, labelledPauli_square, one_kronecker_one]

private theorem pauliWord_moves (i j a : Fin 4) :
    pauliWord i j * singletBell a = singletBell (a ^^^ (i ^^^ j)) * pauliWord i j := by
  have hs : bellShift (pauliWord i j) (i ^^^ j) = pauliWord i j := by
    rw [bellShift_pauliWord, ite_eq_left rfl]
  have hl := projector_mul_bellShift (pauliWord i j) (i ^^^ j) a
  have hr := bellShift_mul_projector (pauliWord i j) (i ^^^ j) a
  rw [hs] at hl hr
  exact hr.trans hl.symm

/-- Bell diagonal amplitude after removing the displacement by the tensor Pauli word. -/
def shiftAmplitude (K : PairMatrix) (i j a : Fin 4) : ℂ :=
  (((pauliWord i j)ᴴ * K) * singletBell a).trace

private theorem bellShift_diagonal_amplitudes (K : PairMatrix) (i j : Fin 4) :
    (pauliWord i j)ᴴ * bellShift K (i ^^^ j) =
      ∑ a, shiftAmplitude K i j a • singletBell a := by
  unfold bellShift
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have h := (congrArg Matrix.conjTranspose (pauliWord_moves i j a)).symm
  simp only [conjTranspose_mul, bell_adjoint] at h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc _ (pauliWord i j)ᴴ]
  exact bell_sandwich a ((pauliWord i j)ᴴ * K)

private theorem bell_mul_diagonal (a : Fin 4) (v : Fin 4 → ℂ) :
    singletBell a * (∑ b, v b • singletBell b) = v a • singletBell a := by
  simp only [Matrix.mul_sum, Matrix.mul_smul]
  rw [Finset.sum_eq_single a, bell_sq]
  · intro b _ h
    simp [bell_mul, Ne.symm h]
  · simp

private theorem bellShift_gram_amplitudes (K : PairMatrix) (i j : Fin 4) :
    (bellShift K (i ^^^ j))ᴴ * bellShift K (i ^^^ j) =
      ∑ a, (Complex.normSq (shiftAmplitude K i j a) : ℂ) • singletBell a := by
  let v := shiftAmplitude K i j
  let W := pauliWord i j
  let D := ∑ a, v a • singletBell a
  have hD : Wᴴ * bellShift K (i ^^^ j) = D := bellShift_diagonal_amplitudes K i j
  have hunitL : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [pauliWord_adjoint, pauliWord_square]
  have hunitR : W * Wᴴ = 1 := by
    dsimp only [W]
    rw [pauliWord_adjoint, pauliWord_square]
  have hK : bellShift K (i ^^^ j) = W * D := by
    rw [← hD, ← Matrix.mul_assoc, hunitR, one_mul]
  rw [hK, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hunitL, one_mul]
  change Dᴴ * (∑ a, v a • singletBell a) = _
  have hadj : Dᴴ = ∑ a, star (v a) • singletBell a := by
    simp only [D, conjTranspose_sum, conjTranspose_smul, bell_adjoint]
  rw [hadj, Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.smul_mul, bell_mul_diagonal, smul_smul, Complex.normSq_eq_conj_mul_self]
  rfl

private theorem born_eq_shift_amplitude (K : PairMatrix) (i j a : Fin 4) :
    bornProbability (K * singletBell a * Kᴴ) (singletBell (a ^^^ (i ^^^ j))) =
      (Complex.normSq (shiftAmplitude K i j a) : ℂ) := by
  let Y := bellShift K (i ^^^ j)
  let P := singletBell a
  let Q := singletBell (a ^^^ (i ^^^ j))
  have hmatching : Q * Y = Y * P :=
    (projector_mul_bellShift K (i ^^^ j) a).trans
      (bellShift_mul_projector K (i ^^^ j) a).symm
  have hborn := bellShift_born K (i ^^^ j) a (a ^^^ (i ^^^ j))
  rw [ite_eq_left rfl] at hborn
  rw [← hborn]
  change bornProbability (Y * P * Yᴴ) Q = _
  have htrace : bornProbability (Y * P * Yᴴ) Q = (P * (Yᴴ * Y)).trace := by
    unfold bornProbability
    calc
      _ = (Q * (Y * P * Yᴴ)).trace := trace_mul_comm _ _
      _ = (((Q * Y) * P) * Yᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (((Y * P) * P) * Yᴴ).trace := by rw [hmatching]
      _ = (Y * P * Yᴴ).trace := by rw [Matrix.mul_assoc Y, show P * P = P from bell_sq a]
      _ = ((Yᴴ * Y) * P).trace := trace_mul_cycle _ _ _
      _ = _ := trace_mul_comm _ _
  rw [htrace, show Yᴴ * Y = _ from bellShift_gram_amplitudes K i j]
  change (singletBell a * (∑ u, (Complex.normSq (shiftAmplitude K i j u) : ℂ) •
    singletBell u)).trace = _
  rw [bell_mul_diagonal, trace_smul, bell_trace]
  simp

/-- A trace-preserving finite family has a unit squared-amplitude budget at every Bell input.
Each displacement can use any one of its Pauli words as reference. -/
private theorem bellShift_total_amplitude_budget {κ : Type*} [Fintype κ] (K : κ → PairMatrix)
    (hK : (∑ s, (K s)ᴴ * K s) = 1) (i j : Fin 4 → Fin 4)
    (hshift : ∀ d, i d ^^^ j d = d) (a : Fin 4) :
    (∑ s, ∑ d, Complex.normSq (shiftAmplitude (K s) (i d) (j d) a)) = 1 := by
  have h := bellShift_complete_kraus K hK
  have hg (s : κ) (d : Fin 4) :
      (bellShift (K s) d)ᴴ * bellShift (K s) d =
        ∑ b, (Complex.normSq (shiftAmplitude (K s) (i d) (j d) b) : ℂ) • singletBell b := by
    simpa only [hshift d] using bellShift_gram_amplitudes (K s) (i d) (j d)
  have htrace := congrArg (fun M : PairMatrix => (singletBell a * M).trace) h
  simp only [Matrix.mul_sum] at htrace
  simp_rw [hg, bell_mul_diagonal] at htrace
  simp only [Matrix.trace_sum, Matrix.trace_smul, bell_trace, smul_eq_mul, mul_one] at htrace
  exact_mod_cast htrace

/-- The eigenvalue of the two-sided Pauli word on the singlet-relative Bell label. -/
def bellEigenvalue (e a : Fin 4) : ℂ := if e = 0 then 1 else -(sign e a : ℂ)

private theorem doublePauli_on_bell (e a : Fin 4) :
    pauliWord e e * singletBell a = bellEigenvalue e a • singletBell a := by
  by_cases h : e = 0
  · subst e
    change ((1 : OneQubitMatrix) ⊗ₖ (1 : OneQubitMatrix)) * singletBell a = _
    rw [one_kronecker_one, one_mul]
    simp [bellEigenvalue]
  · have hw : pauliWord e e = leftPauli e * rightPauli e := by
      rw [← mul_kronecker_mul, mul_one, one_mul]
      rfl
    rw [hw, Matrix.mul_assoc, rightPauli_mul_singletBell e a h, Matrix.mul_smul,
      ← Matrix.mul_assoc, left_sq, one_mul]
    simp [bellEigenvalue, h]

/-- The normalized coefficient for the common displacement word multiplied by a
diagonal Pauli is the normalized Bell-character transform of its amplitudes. -/
private theorem bellShift_pauli_character_mean (K : PairMatrix) (i j e : Fin 4) :
    (((pauliWord i j * pauliWord e e)ᴴ * bellShift K (i ^^^ j)).trace / 4) =
      (∑ a, bellEigenvalue e a * shiftAmplitude K i j a) / 4 := by
  rw [conjTranspose_mul, pauliWord_adjoint e e, Matrix.mul_assoc,
    bellShift_diagonal_amplitudes, Matrix.mul_sum, Matrix.trace_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_smul, doublePauli_on_bell, smul_smul, Matrix.trace_smul, bell_trace]
  simp only [smul_eq_mul, one_mul, mul_comm]

private def pauliProductPhase : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I],
    ![1, -Complex.I, 1, Complex.I], ![1, Complex.I, -Complex.I, 1]]

private theorem pauliProductPhase_unit (a b : Fin 4) :
    Complex.normSq (pauliProductPhase a b) = 1 := by
  fin_cases a <;> fin_cases b <;> simp [pauliProductPhase]

private theorem one_qubit_product (a b : Fin 4) :
    labelledPauli a * labelledPauli b = pauliProductPhase a b • labelledPauli (b ^^^ a) := by
  ext x y
  fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;>
    norm_num [labelledPauli, pauliMatrix, qubitX, qubitZ, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, pauliProductPhase, Complex.I_mul_I]

private theorem relabel_product (i j x y : Fin 4) (h : i ^^^ j = x ^^^ y) :
    pauliWord i j * pauliWord (i ^^^ x) (i ^^^ x) =
      (pauliProductPhase i (i ^^^ x) * pauliProductPhase j (i ^^^ x)) • pauliWord x y := by
  have hx : ∀ i x : Fin 4, (i ^^^ x) ^^^ i = x := by decide
  have hy : ∀ i j x y : Fin 4, i ^^^ j = x ^^^ y → (i ^^^ x) ^^^ j = y := by decide
  simp only [pauliWord, ← mul_kronecker_mul, one_qubit_product, smul_kronecker,
    kronecker_smul, smul_smul, hx, hy _ _ _ _ h]
  rw [mul_comm]

/-- Squared modulus of the normalized Pauli trace for a single Kraus operator. -/
def normalizedPauliWeight (K : PairMatrix) (i j : Fin 4) : ℝ :=
  Complex.normSq ((pauliWord i j * K).trace / 4)

/-- Relabeling a Pauli word inside its displacement replaces its normalized
coefficient by the corresponding Bell-character mean up to a unit phase. -/
private theorem same_shift_weight_eq_character (K : PairMatrix) (i j x y : Fin 4)
    (hshift : i ^^^ j = x ^^^ y) :
    normalizedPauliWeight K x y =
      Complex.normSq ((∑ a, bellEigenvalue (i ^^^ x) a * shiftAmplitude K i j a) / 4) := by
  let γ := pauliProductPhase i (i ^^^ x) * pauliProductPhase j (i ^^^ x)
  have hm := bellShift_pauli_character_mean K i j (i ^^^ x)
  rw [relabel_product i j x y hshift, conjTranspose_smul, pauliWord_adjoint, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, mul_div_assoc] at hm
  change star γ * ((pauliWord x y * bellShift K (i ^^^ j)).trace / 4) =
    (∑ a, bellEigenvalue (i ^^^ x) a * shiftAmplitude K i j a) / 4 at hm
  have hun : Complex.normSq (star γ) = 1 := by
    rw [Complex.star_def, Complex.normSq_conj]
    simp only [γ, Complex.normSq_mul, pauliProductPhase_unit, one_mul]
  have hs := bellShift_pauli_trace K x y (i ^^^ j)
  rw [ite_eq_left hshift] at hs
  have hn := congrArg Complex.normSq hm
  rw [Complex.normSq_mul, hun, one_mul, hs] at hn
  exact hn

/-- The operator and observation identities for a Kraus family split by Bell displacement. -/
def SectorIdentities {κ : Type*} [Fintype κ] (a b : Fin 4)
    (K : κ → PairMatrix) (transition : ℂ) : Prop :=
  (∀ d, (∑ s, bornProbability (bellShift (K s) d * singletBell a * (bellShift (K s) d)ᴴ)
    (singletBell b)) = if b = a ^^^ d then transition else 0) ∧
  (∀ i j, b = a ^^^ (i ^^^ j) →
    transition = ∑ s, (Complex.normSq (shiftAmplitude (K s) i j a) : ℂ)) ∧
  (∀ s d x, bellShift (K s) d * singletBell x = singletBell (x ^^^ d) * K s * singletBell x) ∧
  (∀ s d x, singletBell (x ^^^ d) * bellShift (K s) d =
    singletBell (x ^^^ d) * K s * singletBell x) ∧
  (∀ s, (∑ d, (bellShift (K s) d)ᴴ * bellShift (K s) d) =
    ∑ x, singletBell x * ((K s)ᴴ * K s) * singletBell x) ∧
  (∀ s i j, (pauliWord i j)ᴴ * bellShift (K s) (i ^^^ j) =
    ∑ x, shiftAmplitude (K s) i j x • singletBell x) ∧
  (∀ s i j, (bellShift (K s) (i ^^^ j))ᴴ * bellShift (K s) (i ^^^ j) =
    ∑ x, (Complex.normSq (shiftAmplitude (K s) i j x) : ℂ) • singletBell x) ∧
  (∀ s i j x y, i ^^^ j = x ^^^ y → normalizedPauliWeight (K s) x y =
    Complex.normSq ((∑ u, bellEigenvalue (i ^^^ x) u * shiftAmplitude (K s) i j u) / 4)) ∧
  ((∑ s, (K s)ᴴ * K s) = 1 →
    (∑ s, ∑ d, (bellShift (K s) d)ᴴ * bellShift (K s) d) = 1 ∧
    ∀ (i j : Fin 4 → Fin 4), (∀ d, i d ^^^ j d = d) → ∀ u,
      (∑ s, ∑ d, Complex.normSq (shiftAmplitude (K s) (i d) (j d) u)) = 1)

/-- Splitting a finite Kraus family into Bell XOR sectors preserves its target
Born transition, with exact Gram and Pauli coefficient formulas. -/
theorem bell_kraus_sector_decomposition {κ : Type*} [Fintype κ]
    (a b : Fin 4) (K : κ → PairMatrix) :
    let transition := ∑ s, bornProbability (K s * singletBell a * (K s)ᴴ) (singletBell b)
    SectorIdentities a b K transition := by
  refine ⟨?_, ?_, fun s => bellShift_mul_projector (K s), fun s => projector_mul_bellShift (K s),
    fun s => bellShift_gram_sum (K s), fun s => bellShift_diagonal_amplitudes (K s),
    fun s => bellShift_gram_amplitudes (K s), fun s => same_shift_weight_eq_character (K s), ?_⟩
  · intro d
    simp_rw [bellShift_born]
    split <;> simp_all
  · intro i j h
    subst b
    exact Finset.sum_congr rfl fun s _ => born_eq_shift_amplitude (K s) i j a
  · intro h
    exact ⟨bellShift_complete_kraus K h, bellShift_total_amplitude_budget K h⟩


section BellDiagonalSynthesis

private def bellDiagonal (profile : Fin 4 → ℝ) : PairMatrix :=
  ∑ x, (profile x : ℂ) • singletBell x

private theorem diagonal_mul_bell (profile : Fin 4 → ℝ) (x : Fin 4) :
    bellDiagonal profile * singletBell x = (profile x : ℂ) • singletBell x := by
  unfold bellDiagonal
  rw [Matrix.sum_mul, Finset.sum_eq_single x]
  · simp [bell_sq]
  · intro y _ hy
    simp [bell_mul, hy]
  · simp

private theorem word_diagonal_gram (i j : Fin 4) (profile : Fin 4 → ℝ) :
    (pauliWord i j * bellDiagonal profile)ᴴ * (pauliWord i j * bellDiagonal profile) =
      bellDiagonal (fun x => (profile x)^2) := by
  have hadj : (bellDiagonal profile)ᴴ = bellDiagonal profile := by
    simp [bellDiagonal, conjTranspose_sum, conjTranspose_smul, bell_adjoint]
  rw [Matrix.conjTranspose_mul, hadj, pauliWord_adjoint]
  calc
    _ = bellDiagonal profile * (pauliWord i j * pauliWord i j) * bellDiagonal profile := by
      noncomm_ring
    _ = _ := by
      rw [pauliWord_square, mul_one]
      change bellDiagonal profile * (∑ x, (profile x : ℂ) • singletBell x) =
        ∑ x, (((profile x)^2 : ℝ) : ℂ) • singletBell x
      rw [Matrix.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Matrix.mul_smul, diagonal_mul_bell, smul_smul, ← pow_two, Complex.ofReal_pow]

private theorem word_diagonal_amplitude (i j x : Fin 4) (profile : Fin 4 → ℝ) :
    shiftAmplitude (pauliWord i j * bellDiagonal profile) i j x = (profile x : ℂ) := by
  unfold shiftAmplitude
  rw [pauliWord_adjoint, ← Matrix.mul_assoc, pauliWord_square, one_mul,
    diagonal_mul_bell, Matrix.trace_smul, bell_trace, smul_eq_mul, mul_one]

private theorem word_diagonal_in_shift (i j : Fin 4) (profile : Fin 4 → ℝ) :
    bellShift (pauliWord i j * bellDiagonal profile) (i ^^^ j) =
      pauliWord i j * bellDiagonal profile := by
  unfold bellShift
  calc
    _ = ∑ x, pauliWord i j * (bellDiagonal profile * singletBell x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [Matrix.mul_assoc, diagonal_mul_bell, Matrix.mul_smul, pauliWord_mul_projector]
    _ = _ := by rw [← Matrix.mul_sum, ← Matrix.mul_sum, bell_complete, mul_one]

/-- A Pauli word applied after a real diagonal filter in the Bell basis. -/
def pauliDiagonalKraus (i j : Fin 4) (profile : Fin 4 → ℝ) : PairMatrix :=
  pauliWord i j * bellDiagonal profile

private theorem diagonal_born (i j a b : Fin 4) (profile : Fin 4 → ℝ) :
    let K := pauliDiagonalKraus i j profile
    bornProbability (K * singletBell a * Kᴴ) (singletBell b) =
      if b = a ^^^ (i ^^^ j) then ((profile a ^ 2 : ℝ) : ℂ) else 0 := by
  dsimp only [pauliDiagonalKraus]
  let K := pauliWord i j * bellDiagonal profile
  change bornProbability (K * singletBell a * Kᴴ) (singletBell b) = _
  split_ifs with h
  · subst b
    rw [born_eq_shift_amplitude, show shiftAmplitude K i j a = _ from
      word_diagonal_amplitude i j a profile, Complex.normSq_ofReal, pow_two]
  · have hb := bellShift_born K (i ^^^ j) a b
    rw [show bellShift K (i ^^^ j) = K from word_diagonal_in_shift i j profile,
      ite_eq_right h] at hb
    exact hb

private theorem diagonal_weight (i j x y : Fin 4) (profile : Fin 4 → ℝ) :
    normalizedPauliWeight (pauliDiagonalKraus i j profile) x y =
      if i ^^^ j = x ^^^ y then
        Complex.normSq ((∑ a, bellEigenvalue (i ^^^ x) a * (profile a : ℂ)) / 4)
      else 0 := by
  let K := pauliDiagonalKraus i j profile
  change normalizedPauliWeight K x y = _
  split_ifs with h
  · rw [same_shift_weight_eq_character K i j x y h]
    simp_rw [show ∀ a, shiftAmplitude K i j a = _ from
      fun a => word_diagonal_amplitude i j a profile]
  · unfold normalizedPauliWeight
    have hw := bellShift_pauli_trace K x y (i ^^^ j)
    rw [show bellShift K (i ^^^ j) = K from word_diagonal_in_shift i j profile,
      ite_eq_right h] at hw
    simp [hw]

/-- Bell-diagonal filters with unit squared profiles at each Bell input define a
trace-preserving Kraus family. Every Born transition and every branch Pauli
weight then have the corresponding shift and Bell-character formulas. -/
theorem bell_diagonal_kraus_synthesis {κ : Type*} [Fintype κ]
    (i j : κ → Fin 4) (a b : Fin 4) (profile : κ → Fin 4 → ℝ)
    (hbudget : ∀ x, ∑ s, (profile s x)^2 = 1) :
    let K := fun s => pauliDiagonalKraus (i s) (j s) (profile s)
    let transition := ∑ s, bornProbability (K s * singletBell a * (K s)ᴴ) (singletBell b)
    (∑ s, (K s)ᴴ * K s) = 1 ∧
      transition = (∑ s, if b = a ^^^ (i s ^^^ j s) then ((profile s a ^ 2 : ℝ) : ℂ) else 0) ∧
      ∀ s x y, normalizedPauliWeight (K s) x y =
        if i s ^^^ j s = x ^^^ y then
          Complex.normSq ((∑ u, bellEigenvalue (i s ^^^ x) u * (profile s u : ℂ)) / 4)
        else 0 := by
  refine ⟨?_, ?_, fun s x y => diagonal_weight (i s) (j s) x y (profile s)⟩
  · change (∑ s, (pauliWord (i s) (j s) * bellDiagonal (profile s))ᴴ *
      (pauliWord (i s) (j s) * bellDiagonal (profile s))) = 1
    simp_rw [word_diagonal_gram, bellDiagonal]
    rw [Finset.sum_comm, ← bell_complete]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_smul]
    have htotal := congrArg (fun r : ℝ => (r : ℂ)) (hbudget x)
    rw [Complex.ofReal_sum, Complex.ofReal_one] at htotal
    rw [htotal, one_smul]
  · exact Finset.sum_congr rfl
      fun s _ => diagonal_born (i s) (j s) a b (profile s)

end BellDiagonalSynthesis

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors
