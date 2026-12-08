/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBiasedBell
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingBiasedBell
   mirror-E: none(waiver:kernel-checked-four-label-coupling)
   anchors: []
   utility: none
   digest: Biased Bell inputs give an attained strict calibration gap for actual paired rotations. -/

import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
import D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation
import D5.S3.Quantum.Information.Pauli.PauliMatrix
import D5.S3.Quantum.ProcessReconstruction.HiddenProcessSemigroup

/-! Omega original. -/

set_option autoImplicit false

noncomputable section

/-!
# A strict calibration gap from biased Bell sampling

A simultaneous angle reversal preserves the Bell transition probabilities of the
two product rotations. The two local laws are recovered from the signed Pauli
calibration of that same averaged channel. A nonnegative shared table then has
an XOR bound that the heavier Bell half-pair can exceed.
-/

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell

open Matrix Finset
open scoped BigOperators Kronecker ComplexOrder
open D5.S3.Quantum.FiniteDimensional (bornProbability qubitX qubitZ)
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open D5.S3.Quantum.Foundation.FiniteTraceDistance (act)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence
  (Pauli pauliMatrix)
open D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (bellProjector)
open D5.S3.QuantumBounds.CHSHWitness (bellDensity bellVector complex_sqrt_two_inv_mul_self)
open D5.S3.Quantum.QubitWitnesses (bellCoefficients)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
  (sign xor_table xorTable)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
open UnitaryReconstruction (conjugation conjugation_apply)
open UnitaryReconstruction.GibbsHiddenProcess (mix mix_entry)


abbrev OneQubitMatrix := Matrix (Fin 2) (Fin 2) ℂ
abbrev QubitPair := Fin 2 × Fin 2
abbrev PairMatrix := Matrix QubitPair QubitPair ℂ

def labelledPauli (a : Fin 4) : OneQubitMatrix := pauliMatrix (![Pauli.I,Pauli.X,Pauli.Y,Pauli.Z] a)

/-- A nonuniform normalized Bell input has an unbalanced nonidentity half-pair. -/
theorem exists_unbalanced_pair (μ : Fin 4 → ℝ) (total : ∑ i, μ i = 1)
    (nonuniform : ¬ ∀ i, μ i = 1 / 4) :
    let halfMass := fun t : Fin 4 => μ 0 + μ t
    ∃ t : Fin 4, t ≠ 0 ∧ halfMass t ≠ 1 / 2 := by
  dsimp only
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

noncomputable def twoPointMarginal (t : Fin 4) (weight : ℝ) (a : Fin 4) : ℝ :=
  if a = 0 then 1 - weight else if a = t then weight else 0

private theorem xorWeight_twoPoint_le (t : Fin 4) (ht : t ≠ 0) (weight : ℝ) (m : JointTable)
    (hm : HasMarginals (twoPointMarginal t weight) (twoPointMarginal t weight) m) :
    xorWeight m t ≤ 2 * weight := by
  have hz : ∀ a : Fin 4, (0 : Fin 4) ^^^ a = a := by decide
  have hs : ∀ a : Fin 4, a ^^^ a = (0 : Fin 4) := by decide
  have outside (i j : Fin 4) (hi : i ∉ ({0, t} : Finset (Fin 4))) : m i j = 0 := by
    have hne : ¬ (i = 0 ∨ i = t) := by simpa using hi
    have hsum : (∑ k, m i k) = 0 := by
      rw [hm.2.1]
      simp [twoPointMarginal, not_or.mp hne]
    exact (sum_eq_zero_iff_of_nonneg (fun k _ => hm.1 i k)).mp hsum j (mem_univ j)
  have heq : xorWeight m t = m 0 t + m t 0 := by
    unfold xorWeight
    calc
      (∑ i, m i (i ^^^ t)) = ∑ i ∈ ({0,t} : Finset (Fin 4)), m i (i ^^^ t) := by
        symm
        exact sum_subset (subset_univ _) (fun i _ hi => outside i (i ^^^ t) hi)
      _ = _ := by simp [hz, hs, Ne.symm ht]
  rw [heq]
  calc
    m 0 t + m t 0 ≤ (∑ i, m i t) + ∑ j, m t j :=
      add_le_add (single_le_sum (fun i _ => hm.1 i t) (mem_univ (0 : Fin 4)))
        (single_le_sum (fun j _ => hm.1 t j) (mem_univ (0 : Fin 4)))
    _ = 2 * weight := by
      rw [hm.2.2, hm.2.1]
      simp [twoPointMarginal, ht]
      ring

noncomputable def bestWeight (mass : ℝ) : ℝ := (2 * mass - 1) / (4 * mass)

noncomputable def calibrationGap (mass weight : ℝ) : ℝ := 4 * mass * weight * (1 - weight) - 2 * weight

private theorem calibrationGap_complete_square (mass weight : ℝ) (hpos : 0 < mass) :
    calibrationGap mass weight = (2 * mass - 1) ^ 2 / (4 * mass) -
      4 * mass * (weight - bestWeight mass) ^ 2 := by
  unfold calibrationGap bestWeight
  field_simp
  ring

private theorem calibrationGap_max (mass : ℝ) (hhalf : 1 / 2 < mass) (hcap : mass ≤ 1) :
    let value := (2 * mass - 1) ^ 2 / (4 * mass)
    0 < bestWeight mass ∧ bestWeight mass ≤ 1 / 4 ∧
    calibrationGap mass (bestWeight mass) = value ∧ 0 < value ∧
    IsGreatest {gap | ∃ weight : ℝ, weight ∈ Set.Icc 0 1 ∧ calibrationGap mass weight = gap}
      value := by
  let value := (2 * mass - 1) ^ 2 / (4 * mass)
  have hpos : 0 < mass := by linarith
  have hnum : 0 < 2 * mass - 1 := by linarith
  have hden : 0 < 4 * mass := by positivity
  have hlow : 0 < bestWeight mass := div_pos hnum hden
  have hhigh : bestWeight mass ≤ 1 / 4 :=
    (div_le_iff₀ hden).mpr (by linarith)
  have heq : calibrationGap mass (bestWeight mass) = value := by
    rw [calibrationGap_complete_square _ _ hpos]
    simp [value]
  have hvalue : 0 < value := div_pos (pow_pos hnum _) hden
  refine ⟨hlow, hhigh, heq, hvalue, ⟨bestWeight mass, ⟨hlow.le, hhigh.trans (by norm_num)⟩, heq⟩, ?_⟩
  rintro gap ⟨weight, _, rfl⟩
  rw [calibrationGap_complete_square _ _ hpos]
  exact sub_le_self _ (mul_nonneg hden.le (sq_nonneg _))

def rotation (axis : Fin 4) (c s : ℝ) : OneQubitMatrix :=
  (c : ℂ) • (1 : OneQubitMatrix) + ((s : ℂ) * Complex.I) • labelledPauli axis

private theorem pauli_adjoint (a : Fin 4) : (labelledPauli a)ᴴ = labelledPauli a := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [labelledPauli, pauliMatrix, qubitX, qubitZ, conjTranspose_apply,
      mul_apply, one_apply, Fin.sum_univ_two]

private theorem pauli_square (a : Fin 4) : labelledPauli a * labelledPauli a = 1 := by
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [labelledPauli, pauliMatrix, qubitX, qubitZ, mul_apply, one_apply,
      Fin.sum_univ_two, Complex.I_mul_I]

private theorem rotation_adjoint (a : Fin 4) (c s : ℝ) :
    (rotation a c s)ᴴ = rotation a c (-s) := by
  simp [rotation, conjTranspose_smul, conjTranspose_add, pauli_adjoint]

private theorem rotation_mul_adjoint (a : Fin 4) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    rotation a c s * (rotation a c s)ᴴ = 1 := by
  have hI : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  have hc : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  rw [rotation_adjoint]
  simp only [rotation, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_one, one_mul, pauli_square, Complex.ofReal_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (1 : OneQubitMatrix) i j * hc -
    (1 : OneQubitMatrix) i j * (s : ℂ)^2 * hI

def productRotation (a : Fin 4) (c s : ℝ) (same : Bool) : PairMatrix :=
  rotation a c s ⊗ₖ rotation a c (if same then s else -s)

def rotationChannel (axis : Fin 4) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (same : Bool) :
    QuantumChannel QubitPair QubitPair :=
  conjugation ⟨productRotation axis c s same, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    unfold productRotation
    have h' : c ^ 2 + (if same then s else -s) ^ 2 = 1 := by
      cases same <;> simpa using h
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      rotation_mul_adjoint _ _ _ h, rotation_mul_adjoint _ _ _ h', Matrix.one_kronecker_one]⟩

private theorem pauli_action (a b : Fin 4) (c s : ℝ) :
    rotation a c s * labelledPauli b * (rotation a c s)ᴴ =
      (c : ℂ) ^ 2 • labelledPauli b +
      (s : ℂ) ^ 2 • (labelledPauli a * labelledPauli b * labelledPauli a) +
      (((c : ℂ) * (s : ℂ)) * Complex.I) •
        (labelledPauli a * labelledPauli b - labelledPauli b * labelledPauli a) := by
  have hI : Complex.I ^ 2 = -1 := by rw [pow_two, Complex.I_mul_I]
  rw [rotation_adjoint]
  simp only [rotation, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_one, one_mul, Complex.ofReal_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination
    - ((labelledPauli a * labelledPauli b * labelledPauli a) i j) * (s : ℂ)^2 * hI

private theorem pauli_trace_pair (a b : Fin 4) :
    (labelledPauli a * labelledPauli b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    norm_num [labelledPauli, pauliMatrix, qubitX, qubitZ, Matrix.mul_apply,
      Matrix.trace, Matrix.diag_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.I_mul_I]

private theorem pauli_reflection (axis b : Fin 4) :
    labelledPauli axis * labelledPauli b * labelledPauli axis =
      (if axis = 0 ∨ b = 0 ∨ axis = b then (1 : ℂ) else -1) • labelledPauli b := by
  ext i j
  fin_cases axis <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    norm_num [labelledPauli, pauliMatrix, qubitX, qubitZ, Matrix.mul_apply,
      Matrix.one_apply, Fin.sum_univ_two, Complex.I_mul_I]

def reversedAngleChannel (a : Fin 4) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (same : Bool) :
    QuantumChannel QubitPair QubitPair :=
  mix (1 / 2) (by norm_num) (by norm_num) (rotationChannel a c s h same)
    (rotationChannel a c (-s) (by simpa using h) same)

private theorem rotationChannel_apply (a : Fin 4) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
    (same : Bool) (probe : PairMatrix) :
    act (rotationChannel a c s h same) probe =
      productRotation a c s same * probe * (productRotation a c s same)ᴴ := by
  exact conjugation_apply _ _

/-- The averaged channel acts by the two opposite-angle unitary conjugations. -/
theorem reversedAngleChannel_apply (a : Fin 4) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1)
    (same : Bool) (probe : PairMatrix) :
    act (reversedAngleChannel a c s h same) probe =
      (1 / 2 : ℂ) •
        (productRotation a c s same * probe * (productRotation a c s same)ᴴ +
          productRotation a c (-s) same * probe * (productRotation a c (-s) same)ᴴ) := by
  calc
    _ = (1 / 2 : ℂ) • (act (rotationChannel a c s h same) probe +
          act (rotationChannel a c (-s) (by simpa using h) same) probe) := by
      ext i j
      rw [reversedAngleChannel, mix_entry]
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_sub]
      ring
    _ = _ := by rw [rotationChannel_apply, rotationChannel_apply]

def localAxis (left : Bool) (a : Fin 4) : PairMatrix :=
  if left then labelledPauli a ⊗ₖ (1 : OneQubitMatrix)
  else (1 : OneQubitMatrix) ⊗ₖ labelledPauli a

private theorem averaged_local_pauli (a b : Fin 4) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (1 / 2 : ℂ) •
      (rotation a c s * labelledPauli b * (rotation a c s)ᴴ +
       rotation a c (-s) * labelledPauli b * (rotation a c (-s))ᴴ) =
    (if a = 0 ∨ b = 0 ∨ a = b then (1 : ℂ) else 1 - 2 * (s : ℂ) ^ 2) • labelledPauli b := by
  have hc : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast h
  rw [pauli_action a b c s, pauli_action a b c (-s), pauli_reflection]
  ext i j
  simp only [Complex.ofReal_neg, neg_sq, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  split_ifs with hs
  · linear_combination (labelledPauli b i j) * hc
  · linear_combination (labelledPauli b i j) * hc

private theorem reversedAngleChannel_localAxis (a b : Fin 4) (c s : ℝ)
    (h : c ^ 2 + s ^ 2 = 1) (same left : Bool) :
    act (reversedAngleChannel a c s h same) (localAxis left b) =
      (if a = 0 ∨ b = 0 ∨ a = b then (1 : ℂ) else 1 - 2 * (s : ℂ) ^ 2) • localAxis left b := by
  have hneg : c ^ 2 + (-s) ^ 2 = 1 := by simpa using h
  rw [reversedAngleChannel_apply]
  cases left <;> cases same <;>
    simp only [localAxis, productRotation, Bool.false_eq_true, ite_false, ite_true, neg_neg,
      conjTranspose_kronecker, ← mul_kronecker_mul, mul_one,
      rotation_mul_adjoint _ _ _ h, rotation_mul_adjoint _ _ _ hneg]
  · rw [← kronecker_add, ← kronecker_smul, add_comm, averaged_local_pauli, kronecker_smul]
    exact h
  · rw [← kronecker_add, ← kronecker_smul, averaged_local_pauli, kronecker_smul]
    exact h
  · rw [← add_kronecker, ← smul_kronecker, averaged_local_pauli, smul_kronecker]
    exact h
  · rw [← add_kronecker, ← smul_kronecker, averaged_local_pauli, smul_kronecker]
    exact h

def localTransfer (channel : QuantumChannel QubitPair QubitPair) (left : Bool) (b : Fin 4) : ℝ :=
  ((act channel (localAxis left b) * localAxis left b).trace / 4).re

private theorem reversedAngleChannel_localTransfer (a b : Fin 4) (ha : a ≠ 0) (hb : b ≠ 0)
    (c s : ℝ) (same left : Bool) (h : c ^ 2 + s ^ 2 = 1) :
    localTransfer (reversedAngleChannel a c s h same) left b =
      if b = a then 1 else 1 - 2 * s ^ 2 := by
  have htrace : (localAxis left b * localAxis left b).trace = 4 := by
    have htr : (1 : OneQubitMatrix).trace = 2 := by simp [Matrix.trace_one]
    cases left <;>
      simp [localAxis, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, pauli_trace_pair, htr] <;>
      norm_num
  unfold localTransfer
  rw [reversedAngleChannel_localAxis, Matrix.smul_mul, Matrix.trace_smul, htrace]
  by_cases hba : b = a
  · simp [ha, hba, smul_eq_mul]
  · have hab : a ≠ b := Ne.symm hba
    simp [ha, hb, hba, hab, smul_eq_mul, pow_two]

private theorem localLaw_of_diagonal (a label : Fin 4) (ha : a ≠ 0) (weight : ℝ) :
    (1 + ∑ b : Fin 3, (if b.succ = a then 1 else 1 - 2 * weight) * (sign b.succ label : ℝ)) / 4 =
      (if label = 0 then 1 - weight else if label = a then weight else 0) := by
  rw [Fin.sum_univ_three]
  fin_cases a
  · exact (ha rfl).elim
  all_goals
    fin_cases label <;> norm_num [sign] <;> ring

/-- Bell labels relative to the singlet, ordered as the Pauli labels. -/
def singletBell (a : Fin 4) : PairMatrix := bellProjector (![3,1,0,2] a)

abbrev leftPauli (axis : Fin 4) : PairMatrix :=
  labelledPauli axis ⊗ₖ (1 : OneQubitMatrix)

abbrev rightPauli (axis : Fin 4) : PairMatrix :=
  (1 : OneQubitMatrix) ⊗ₖ labelledPauli axis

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

private theorem left_adjoint (axis : Fin 4) : (leftPauli axis)ᴴ = leftPauli axis := by
  rw [conjTranspose_kronecker, conjTranspose_one]
  congr 1
  ext i j
  fin_cases axis <;> fin_cases i <;> fin_cases j <;>
    norm_num [labelledPauli, pauliMatrix, qubitX, qubitZ, conjTranspose_apply, mul_apply,
      one_apply, Fin.sum_univ_two]

private theorem left_sq (axis : Fin 4) : leftPauli axis * leftPauli axis = 1 := by
  rw [← mul_kronecker_mul, mul_one]
  have h : labelledPauli axis * labelledPauli axis = 1 := by
    ext i j
    fin_cases axis <;> fin_cases i <;> fin_cases j <;>
      norm_num [labelledPauli, pauliMatrix, qubitX, qubitZ, mul_apply, one_apply,
        Fin.sum_univ_two, Complex.I_mul_I]
  rw [h, one_kronecker_one]

private theorem projector_adjoint (a : Fin 4) : (singletBell a)ᴴ = singletBell a := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [singletBell, bellProjector, bellDensity, bellVector, bellCoefficients,
      vecMulVec, complex_sqrt_two_inv_mul_self, conjTranspose_apply]

set_option maxHeartbeats 1000000 in
private theorem projector_mul (a b : Fin 4) :
    singletBell a * singletBell b = if a = b then singletBell a else 0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [singletBell, bellProjector, bellDensity, bellVector, bellCoefficients, vecMulVec,
      complex_sqrt_two_inv_mul_self, mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem projector_trace (a : Fin 4) : (singletBell a).trace = 1 := by
  fin_cases a <;>
    norm_num [singletBell, bellProjector, bellDensity, bellVector, bellCoefficients, vecMulVec,
      complex_sqrt_two_inv_mul_self, trace, diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem born_projector (a b : Fin 4) :
    bornProbability (singletBell a) (singletBell b) = if a = b then 1 else 0 := by
  rw [bornProbability, projector_mul]
  split_ifs <;> simp [projector_trace]

private theorem xor_ne_self : ∀ axis a : Fin 4, axis ≠ 0 → a ^^^ axis ≠ a := by decide

private theorem projector_sq (a : Fin 4) : singletBell a * singletBell a = singletBell a := by
  simp [projector_mul]

private theorem born_left_zero (axis a b : Fin 4) (ht : axis ≠ 0) :
    bornProbability (leftPauli axis * singletBell a) (singletBell b) = 0 := by
  unfold bornProbability
  rw [Matrix.mul_assoc, projector_mul]
  split_ifs with hab
  · have he : leftPauli axis * singletBell a = singletBell (a ^^^ axis) * leftPauli axis := by
      rw [← leftPauli_conjugates_singletBell, Matrix.mul_assoc _ (leftPauli axis) _,
        left_sq, mul_one]
    calc
      _ = (leftPauli axis * singletBell a * singletBell a).trace := by
        rw [Matrix.mul_assoc, projector_sq]
      _ = (singletBell a * (leftPauli axis * singletBell a)).trace :=
        trace_mul_comm _ _
      _ = ((singletBell a * singletBell (a ^^^ axis)) * leftPauli axis).trace := by
        rw [he, Matrix.mul_assoc]
      _ = 0 := by
        simp [projector_mul, Ne.symm (xor_ne_self axis a ht)]
  · simp

private theorem born_right_zero (axis a b : Fin 4) (ht : axis ≠ 0) :
    bornProbability (singletBell a * leftPauli axis) (singletBell b) = 0 := by
  have h := born_left_zero axis b a ht
  unfold bornProbability at h ⊢
  rw [Matrix.mul_assoc, Matrix.trace_mul_comm (singletBell a)]
  exact h

def activePair (axis input : Fin 4) (same : Bool) : Prop :=
  if same then ¬ (input = 0 ∨ input = axis) else input = 0 ∨ input = axis

instance (axis input : Fin 4) (same : Bool) : Decidable (activePair axis input same) :=
  inferInstanceAs (Decidable (if same then ¬ (input = 0 ∨ input = axis) else input = 0 ∨ input = axis))

private def angleSign (same : Bool) : ℝ := if same then 1 else -1

private theorem angle_mul_sign (axis input : Fin 4) (same : Bool) (ht : axis ≠ 0) :
    (angleSign same : ℂ) * (sign axis input : ℂ) =
      if activePair axis input same then -1 else 1 := by
  have hs : sign axis input = if input = 0 ∨ input = axis then 1 else -1 := by
    simp [sign, ht, eq_comm]
  rw [hs]
  cases same <;> simp only [angleSign, activePair, ite_true, Bool.false_eq_true, ite_false]
  all_goals split_ifs <;> norm_num

private theorem product_left_action (axis input : Fin 4) (ht : axis ≠ 0)
    (c s : ℝ) (same : Bool) :
    productRotation axis c s same * singletBell input =
      (if activePair axis input same then (c : ℂ)^2 - (s : ℂ)^2 else (c : ℂ)^2 + (s : ℂ)^2) •
        singletBell input +
      (if activePair axis input same then (2 * (c : ℂ) * (s : ℂ)) * Complex.I else 0) •
        (leftPauli axis * singletBell input) := by
  have hs : ((if same then s else -s : ℝ) : ℂ) = (angleSign same : ℂ) * (s : ℂ) := by
    cases same <;> simp [angleSign]
  have hLR : (labelledPauli axis ⊗ₖ labelledPauli axis) * singletBell input =
      (-(sign axis input : ℂ)) • singletBell input := by
    rw [show labelledPauli axis ⊗ₖ labelledPauli axis = leftPauli axis * rightPauli axis by
      rw [← mul_kronecker_mul, mul_one, one_mul]]
    rw [Matrix.mul_assoc, rightPauli_mul_singletBell axis input ht, Matrix.mul_smul,
      ← Matrix.mul_assoc, left_sq, one_mul]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  unfold productRotation rotation
  simp only [hs, add_kronecker, kronecker_add, smul_kronecker, kronecker_smul,
    smul_smul, one_kronecker_one, Matrix.add_mul, Matrix.smul_mul, one_mul,
    rightPauli_mul_singletBell axis input ht, hLR]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have he := angle_mul_sign axis input same ht
  by_cases hp : activePair axis input same <;> simp only [hp, ite_true, ite_false] at he ⊢
  all_goals
    linear_combination ((s : ℂ)^2 * (singletBell input) i j) * he -
      ((c : ℂ) * (s : ℂ) * Complex.I * (leftPauli axis * singletBell input) i j) * he -
      ((s : ℂ)^2 * (angleSign same : ℂ) * (sign axis input : ℂ) * (singletBell input) i j) * hI

private theorem rotation_bell_probability (axis input output : Fin 4) (ht : axis ≠ 0)
    (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (same : Bool) :
    (bornProbability (act (rotationChannel axis c s h same) (singletBell input))
      (singletBell output)).re =
      if activePair axis input same then
        if output = input ^^^ axis then 4 * s^2 * (1-s^2)
        else if output = input then 1 - 4 * s^2 * (1-s^2) else 0
      else if output = input then 1 else 0 := by
  rw [rotationChannel_apply]
  let P := singletBell input
  let A := productRotation axis c s same
  let L := leftPauli axis
  have hfactor : A * P * Aᴴ = (A * P) * (A * P)ᴴ := by
    change A * singletBell input * Aᴴ = (A * singletBell input) * (A * singletBell input)ᴴ
    rw [conjTranspose_mul, projector_adjoint]
    calc
      _ = A * (singletBell input * singletBell input) * Aᴴ := by rw [projector_sq]
      _ = _ := by simp only [Matrix.mul_assoc]
  change (bornProbability (A * P * Aᴴ) (singletBell output)).re = _
  rw [hfactor]
  change (bornProbability
    ((productRotation axis c s same * singletBell input) *
      (productRotation axis c s same * singletBell input)ᴴ) (singletBell output)).re = _
  rw [product_left_action axis input ht]
  by_cases hp : activePair axis input same
  · simp only [hp, ite_true, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
      projector_adjoint, left_adjoint, Matrix.add_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul]
    rw [show singletBell input * (singletBell input * L) = singletBell input * L by
          rw [← Matrix.mul_assoc, projector_sq],
      show (L * singletBell input) * singletBell input = L * singletBell input by
          rw [Matrix.mul_assoc, projector_sq],
      show (L * singletBell input) * (singletBell input * L) = singletBell (input ^^^ axis) by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc L, projector_sq,
            leftPauli_conjugates_singletBell],
      projector_sq]
    simp only [bornProbability, Matrix.add_mul, Matrix.smul_mul, trace_add, trace_smul, smul_eq_mul]
    rw [← bornProbability, ← bornProbability, ← bornProbability, ← bornProbability,
      born_projector, born_right_zero axis input output ht, born_left_zero axis input output ht,
      born_projector]
    have hn := xor_ne_self axis input ht
    by_cases hout : output = input ^^^ axis
    · subst output
      simp [Ne.symm hn, Complex.mul_re, Complex.mul_im, pow_two]
      linear_combination 4 * s^2 * h
    · by_cases hin : output = input
      · subst output
        simp [Ne.symm hn, hn, Complex.mul_re, Complex.mul_im,
          Complex.sub_re, Complex.sub_im, pow_two]
        linear_combination (c^2 - s^2 + 1 - 2*s^2) * h
      · simp [hout, Ne.symm hout, hin, Ne.symm hin]
  · have hc : (c : ℂ)^2 + (s : ℂ)^2 = 1 := by exact_mod_cast h
    simp only [hp, ite_false, hc, one_smul, zero_smul, add_zero, projector_adjoint,
      projector_sq]
    rw [born_projector]
    by_cases he : output = input
    · subst output
      simp
    · simp [he, Ne.symm he]

private theorem rotation_bell_probability_negate (axis input output : Fin 4) (ht : axis ≠ 0)
    (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (same : Bool) :
    (bornProbability (act (rotationChannel axis c (-s) (by simpa using h) same) (singletBell input))
      (singletBell output)).re =
    (bornProbability (act (rotationChannel axis c s h same) (singletBell input))
      (singletBell output)).re := by
  rw [rotation_bell_probability axis input output ht, rotation_bell_probability axis input output ht]
  simp

def localLaw (channel : QuantumChannel QubitPair QubitPair) (left : Bool) (label : Fin 4) : ℝ :=
  (1 + ∑ b : Fin 3, localTransfer channel left b.succ * (sign b.succ label : ℝ)) / 4

def bellXorLaw (channel : QuantumChannel QubitPair QubitPair) (μ : Fin 4 → ℝ) (label : Fin 4) : ℝ :=
  ∑ a : Fin 4, μ a * (bornProbability (act channel (singletBell a)) (singletBell (a ^^^ label))).re

def activeMass (μ : Fin 4 → ℝ) (axis : Fin 4) (same : Bool) : ℝ :=
  ∑ a : Fin 4, if activePair axis a same then μ a else 0

private theorem activeMass_eq (μ : Fin 4 → ℝ) (htotal : ∑ a, μ a = 1)
    (axis : Fin 4) (ht : axis ≠ 0) (same : Bool) :
    activeMass μ axis same = if same then 1 - (μ 0 + μ axis) else μ 0 + μ axis := by
  rw [Fin.sum_univ_four] at htotal
  unfold activeMass
  cases same <;> fin_cases axis <;>
    norm_num [activePair, Fin.sum_univ_four] at * <;> linarith

private theorem mix_bell_probability (axis input output : Fin 4) (ht : axis ≠ 0)
    (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (same : Bool) :
    (bornProbability (act (reversedAngleChannel axis c s h same) (singletBell input))
      (singletBell output)).re =
    (bornProbability (act (rotationChannel axis c s h same) (singletBell input))
      (singletBell output)).re := by
  have he := rotation_bell_probability_negate axis input output ht c s h same
  rw [reversedAngleChannel_apply, ← rotationChannel_apply axis c s h same,
    ← rotationChannel_apply axis c (-s) (by simpa using h) same]
  unfold bornProbability at he ⊢
  rw [Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul, Matrix.trace_add]
  simp only [smul_eq_mul, Complex.mul_re, Complex.add_re]
  norm_num
  rw [he]
  ring

/-- The Bell transition probabilities of the averaged channel and either
angle branch agree, with an explicit formula on the active input pair. -/
theorem reversed_angle_bell_probability (axis input output : Fin 4) (same : Bool)
    (ht : axis ≠ 0) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    (bornProbability (act (reversedAngleChannel axis c s h same) (singletBell input))
      (singletBell output)).re =
      if activePair axis input same then
        if output = input ^^^ axis then 4 * s^2 * (1-s^2)
        else if output = input then 1 - 4 * s^2 * (1-s^2) else 0
      else if output = input then 1 else 0 := by
  rw [mix_bell_probability axis input output ht c s h same]
  exact rotation_bell_probability axis input output ht c s h same

private theorem branch_localLaw (axis : Fin 4) (ht : axis ≠ 0)
    (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (same left : Bool) :
    localLaw (reversedAngleChannel axis c s h same) left = twoPointMarginal axis (s^2) := by
  funext label
  unfold localLaw twoPointMarginal
  simp_rw [reversedAngleChannel_localTransfer axis _ ht (Fin.succ_ne_zero _) c s same left h]
  exact localLaw_of_diagonal axis label ht (s^2)

private theorem branch_bellXor (axis : Fin 4) (ht : axis ≠ 0)
    (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (same : Bool) (μ : Fin 4 → ℝ) :
    bellXorLaw (reversedAngleChannel axis c s h same) μ axis
      = 4 * activeMass μ axis same * (s^2) * (1-s^2) := by
  unfold bellXorLaw activeMass
  rw [show ∀ x : ℝ, 4*x*(s^2)*(1-s^2) = x * (4*s^2*(1-s^2)) from fun x => by ring,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  have hne : a ^^^ axis ≠ a := by
    fin_cases axis
    · exact (ht rfl).elim
    all_goals fin_cases a <;> decide
  rw [mix_bell_probability axis a _ ht, rotation_bell_probability axis a _ ht]
  by_cases ha : activePair axis a same <;> simp [ha, hne]

/-- At fixed axis and active pair, the same observed gap for every rotation parameter. -/
private theorem rotation_calibration_gap (μ : Fin 4 → ℝ) (axis : Fin 4) (ht : axis ≠ 0)
    (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (same : Bool) :
    let channel := reversedAngleChannel axis c s h same
    bellXorLaw channel μ axis - localLaw channel true axis - localLaw channel false axis =
      calibrationGap (activeMass μ axis same) (s ^ 2) := by
  dsimp only
  rw [branch_bellXor axis ht, branch_localLaw axis ht, branch_localLaw axis ht]
  simp [twoPointMarginal, ht, calibrationGap]
  ring

/-- The choice between equal and opposite angles activates the heavier half-pair. -/
def heavierHalfPairMass (μ : Fin 4 → ℝ) (axis : Fin 4) : ℝ :=
  max (μ 0 + μ axis) (1 - (μ 0 + μ axis))

/-- The attained calibration gap at an axis with a heavier half-pair. -/
def optimalCalibrationGap (μ : Fin 4 → ℝ) (axis : Fin 4) : ℝ :=
  let mass := heavierHalfPairMass μ axis
  (2 * mass - 1) ^ 2 / (4 * mass)

/-- The violation of the two-local-marginal upper bound on the Bell XOR law. -/
def observedGap (channel : QuantumChannel QubitPair QubitPair)
    (μ : Fin 4 → ℝ) (axis : Fin 4) : ℝ :=
  bellXorLaw channel μ axis - localLaw channel true axis - localLaw channel false axis

/-- An attained strict obstruction with the actual gap maximized over both sign
choices and all rotation weights at this axis. -/
def SharpRotationObstruction (μ : Fin 4 → ℝ) (axis : Fin 4) (gap : ℝ) : Prop :=
  let mass := heavierHalfPairMass μ axis
  ∃ (same : Bool) (c s : ℝ) (circle : c ^ 2 + s ^ 2 = 1),
    let channel := reversedAngleChannel axis c s circle same
    s ^ 2 = bestWeight mass ∧
    localLaw channel true = twoPointMarginal axis (bestWeight mass) ∧
    localLaw channel false = twoPointMarginal axis (bestWeight mass) ∧
    bellXorLaw channel μ axis = 4 * mass * bestWeight mass * (1 - bestWeight mass) ∧
    observedGap channel μ axis = gap ∧
    0 < gap ∧
    (∀ left b, act channel (localAxis left b) =
      (if b = 0 ∨ b = axis then (1 : ℂ) else 1 - 2 * (s : ℂ) ^ 2) • localAxis left b) ∧
    IsGreatest {g | ∃ (signChoice : Bool) (d e : ℝ) (h : d ^ 2 + e ^ 2 = 1),
      g = observedGap (reversedAngleChannel axis d e h signChoice) μ axis} gap ∧
    (¬ ∃ m, HasMarginals (localLaw channel true) (localLaw channel false) m ∧
      ∀ a, xorWeight m a = bellXorLaw channel μ a)

private theorem sharp_rotation_at_axis (μ : Fin 4 → ℝ) (hnn : ∀ a, 0 ≤ μ a)
    (htotal : ∑ a, μ a = 1) (axis : Fin 4) (ht : axis ≠ 0) (hα : μ 0 + μ axis ≠ 1 / 2) :
    SharpRotationObstruction μ axis (optimalCalibrationGap μ axis) := by
  let alpha := μ 0 + μ axis
  let mass := max alpha (1 - alpha)
  have halpha0 : 0 ≤ alpha := add_nonneg (hnn 0) (hnn axis)
  have halpha1 : alpha ≤ 1 := by
    rw [← htotal, Fin.sum_univ_four]
    fin_cases axis
    · exact (ht rfl).elim
    all_goals dsimp [alpha]; linarith [hnn 1, hnn 2, hnn 3]
  have hhalf : 1 / 2 < mass := by
    rcases lt_or_gt_of_ne hα with hl | hr
    · exact lt_of_lt_of_le (by linarith) (le_max_right alpha (1-alpha))
    · exact lt_of_lt_of_le hr (le_max_left alpha (1-alpha))
  have hcap : mass ≤ 1 := max_le halpha1 (by linarith)
  obtain ⟨hw0, hw1, hopt, hpositive, hgreatest⟩ := calibrationGap_max mass hhalf hcap
  let s := Real.sqrt (bestWeight mass)
  let c := Real.sqrt (1 - bestWeight mass)
  have hs : s ^ 2 = bestWeight mass := Real.sq_sqrt hw0.le
  have hc : c ^ 2 = 1 - bestWeight mass := Real.sq_sqrt (by linarith)
  have hnorm : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; ring
  let same : Bool := decide (alpha < 1/2)
  let channel := reversedAngleChannel axis c s hnorm same
  have hmass : activeMass μ axis same = mass := by
    rw [activeMass_eq μ htotal axis ht]
    change (if same then 1-alpha else alpha) = max alpha (1-alpha)
    by_cases h : alpha < (1 : ℝ)/2
    · have hs' : same = true := decide_eq_true h
      rw [hs', ite_eq_left rfl, max_eq_right (by linarith)]
    · have hs' : same = false := decide_eq_false h
      rw [hs', ite_eq_right Bool.false_ne_true, max_eq_left (by linarith)]
  have hleft := branch_localLaw axis ht c s hnorm same true
  have hright := branch_localLaw axis ht c s hnorm same false
  have hx := branch_bellXor axis ht c s hnorm same μ
  rw [hs] at hleft hright
  rw [hmass, hs] at hx
  have hgap : observedGap channel μ axis = optimalCalibrationGap μ axis := by
    change observedGap channel μ axis = (2 * mass - 1) ^ 2 / (4 * mass)
    change bellXorLaw channel μ axis - localLaw channel true axis
      - localLaw channel false axis = _
    rw [hleft, hright, hx]
    simp [twoPointMarginal, ht]
    unfold calibrationGap at hopt
    linarith
  refine ⟨same, c, s, hnorm, hs, hleft, hright, hx, hgap, hpositive, ?_, ?_, ?_⟩
  · intro left b
    simpa [ht, eq_comm (a := axis)] using
      reversedAngleChannel_localAxis axis b c s hnorm same left
  · refine ⟨⟨same, c, s, hnorm, hgap.symm⟩, ?_⟩
    rintro g ⟨choice, d, e, hd, rfl⟩
    have hweight0 : 0 ≤ e ^ 2 := sq_nonneg _
    have hweight1 : e ^ 2 ≤ 1 := by nlinarith [sq_nonneg d]
    have hchoice : activeMass μ axis choice ≤ mass := by
      rw [activeMass_eq μ htotal axis ht]
      change (if choice then 1 - alpha else alpha) ≤ max alpha (1 - alpha)
      cases choice <;> simp
    have hmonotone : calibrationGap (activeMass μ axis choice) (e ^ 2) ≤
        calibrationGap mass (e ^ 2) := by
      unfold calibrationGap
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hchoice) hweight0)
        (sub_nonneg.mpr hweight1)]
    have hfamily := hgreatest.2 ⟨e ^ 2, ⟨hweight0, hweight1⟩, rfl⟩
    change observedGap (reversedAngleChannel axis d e hd choice) μ axis ≤ _
    change (_ : ℝ) ≤ (2 * mass - 1) ^ 2 / (4 * mass)
    unfold observedGap
    rw [rotation_calibration_gap μ axis ht d e hd choice]
    exact hmonotone.trans hfamily
  · rintro ⟨table, hm, hxTable⟩
    rw [hleft, hright] at hm
    have hb := xorWeight_twoPoint_le axis ht (bestWeight mass) table hm
    rw [hxTable axis, hx] at hb
    unfold calibrationGap at hopt
    linarith

/-- Every unbalanced axis yields the attained operational calibration gap, and
every nonuniform Bell-input law has an axis with such a strict obstruction. -/
theorem biased_bell_calibration_obstruction (axis : Fin 4) (μ : Fin 4 → ℝ)
    (hnn : ∀ a, 0 ≤ μ a) (htotal : ∑ a, μ a = 1) :
    let gap := optimalCalibrationGap μ axis
    (axis ≠ 0 → μ 0 + μ axis ≠ 1 / 2 → SharpRotationObstruction μ axis gap) ∧
    (¬ (∀ a, μ a = 1 / 4) →
      ∃ t ≠ 0, SharpRotationObstruction μ t (optimalCalibrationGap μ t)) := by
  refine ⟨sharp_rotation_at_axis μ hnn htotal axis, ?_⟩
  intro hbiased
  obtain ⟨t, ht, hunbalanced⟩ := exists_unbalanced_pair μ htotal hbiased
  exact ⟨t, ht, sharp_rotation_at_axis μ hnn htotal t ht hunbalanced⟩

end D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
