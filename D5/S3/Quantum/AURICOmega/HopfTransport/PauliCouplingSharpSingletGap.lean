/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSharpSingletGap
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PauliCouplingSharpSingletGap
   mirror-E: none(waiver:kernel-checked-operational-bound)
   anchors: []
   utility: none
   digest: The attained sharp singlet gap above the matched local Pauli marginal cap. -/

import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import D5.S3.Quantum.Foundation.FiniteStateChannelReindex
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
open D5.S3.Quantum.FiniteDimensional (qubitX qubitZ bornProbability)
open D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open D5.S3.Quantum.Foundation.FiniteTraceDistance (act)
open D5.S3.Quantum.Foundation.FiniteKrausChannel
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open D5.S3.Quantum.Information.StabilizerPairLocalUnitaryInequivalence (pauliMatrix)
open D5.S3.Quantum.QuantumChannels.SicKFidelity.SicKFidelityPauliWeight
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal (JointTable HasMarginals)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
  (sign)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell
  (matrixOfChannel operational_pauli_process_table processTable signedReadout tomographicLaw)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell (PairMatrix labelledPauli)
open D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors (pauliWord normalizedPauliWeight)

private abbrev axisLabel := (finTwoArrowEquiv (Fin 4)).symm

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

private abbrev Pair := Fin 2 × Fin 2
private abbrev e : QubitIndex 2 ≃ Pair := finTwoArrowEquiv (Fin 2)

private def pairToArrowChannel (C : QuantumChannel Pair Pair) :
    QuantumChannel (QubitIndex 2) (QubitIndex 2) :=
  (QuantumChannel.reindex e.symm).comp (C.comp (QuantumChannel.reindex e))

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

/-- For any supplied CPTP channel, the canonical Pauli table supplies the
marginals of its Kraus weights. The same Kraus representation gives the
channel's measured singlet Born scores. -/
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
  have htable : processTable Λ = w := by
    funext i j
    exact kraus_weights Λ rep.1 hm i j
  obtain ⟨hmarginals, hmass, _, _⟩ := operational_pauli_process_table channel
  change HasMarginals (leftLaw Λ) (rightLaw Λ) (processTable Λ) at hmarginals
  change (∑ i, ∑ j, processTable Λ i j) = 1 at hmass
  rw [htable] at hmarginals hmass
  refine ⟨K, hpair, hmarginals, hmass, ?_⟩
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
  obtain ⟨hmarginals, hmass, _, _⟩ := operational_pauli_process_table Ch
  refine ⟨Ch, ?_, ?_, ?_, ?_⟩
  · intro i
    exact (hmarginals.2.1 i).symm.trans (Finset.sum_congr rfl (fun j _ => hweights i j))
  · intro j
    exact (hmarginals.2.2 j).symm.trans (Finset.sum_congr rfl (fun i _ => hweights i j))
  · calc
      (∑ j, rightLaw Λ j) = ∑ j, ∑ i, processTable Λ i j :=
        Finset.sum_congr rfl fun j _ => (hmarginals.2.2 j).symm
      _ = 1 := Finset.sum_comm.trans hmass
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
