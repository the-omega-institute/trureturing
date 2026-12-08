import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell

set_option autoImplicit false

noncomputable section

open scoped BigOperators CStarAlgebra
open Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel (finite_kraus_quantum_channel)
open _root_.D5.S3.Quantum.FiniteDimensional (bornProbability)
open _root_.D5.S3.Quantum.QuantumChannels.SicKFidelity.SicKFidelityPauliWeight
  (QubitIndex)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal
  (JointTable HasMarginals xorWeight)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingReadoutCalibration
  (coefficient)
open _root_.D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation
  (bellProjector)
open _root_.D5.S3.QuantumBounds.CHSHWitness
  (bellDensity bellVector complex_sqrt_two_inv_mul_self)
open _root_.D5.S3.Quantum.QubitWitnesses (bellCoefficients)

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell

private abbrev Index := QubitIndex 2
private abbrev Channel := QuantumChannel Index Index
private abbrev Op := Matrix Index Index ℂ

abbrev bellSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Channel) (fun _ => Fin 4 → ℝ)

def bellActual : Realization bellSignature :=
  realize bellSignature (fun _ _ channel => bellDifferenceLaw (matrixOfChannel channel))
    (fun e => nomatch e)

def bellRejected : Realization bellSignature :=
  realize bellSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev bellArena : Arena where
  signature := bellSignature
  Law model := ∀ channel : Channel,
    let Λ := matrixOfChannel channel
    let q := model.readout () () channel
    ∃ m : JointTable,
      HasMarginals (tomographicLaw (fun a => signedReadout Λ a 0))
        (tomographicLaw (signedReadout Λ 0)) m ∧
      (∑ i, ∑ j, m i j) = 1 ∧
      (∀ a b, signedReadout Λ a b = coefficient m (a, b)) ∧
      q = xorWeight m

private def phaseValue (nontrivial : Bool) (i : Index) : ℂ :=
  if nontrivial = true ∧ i 0 = 1 then -1 else 1

private def testKraus (nontrivial : Bool) (_ : Unit) : Op :=
  Matrix.diagonal (phaseValue nontrivial)

private theorem testKraus_complete (nontrivial : Bool) :
    (∑ k : Unit, (testKraus nontrivial k).conjTranspose * testKraus nontrivial k) = 1 := by
  rw [Fintype.sum_unique]
  unfold testKraus
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hphase : nontrivial = true ∧ i 0 = 1 <;>
      simp [phaseValue, hphase]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

private def testChannel (nontrivial : Bool) : Channel :=
  (finite_kraus_quantum_channel (testKraus nontrivial) (testKraus_complete nontrivial)).choose

private theorem testChannel_entry (nontrivial : Bool) (A : Op) (i j : Index) :
    matrixOfChannel (testChannel nontrivial) A i j =
      phaseValue nontrivial i * A i j * star (phaseValue nontrivial j) := by
  have h := (finite_kraus_quantum_channel (testKraus nontrivial)
    (testKraus_complete nontrivial)).choose_spec A
  change matrixOfChannel (testChannel nontrivial) A = _ at h
  rw [h, Fintype.sum_unique]
  simp only [testKraus, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.star_apply]

private theorem sum_index (f : Index → ℂ) :
    (∑ i : Index, f i) = ∑ a : Fin 2, ∑ b : Fin 2, f ![a, b] := by
  calc
    _ = ∑ i : Fin 2 × Fin 2, f ((finTwoArrowEquiv (Fin 2)).symm i) :=
      ((finTwoArrowEquiv (Fin 2)).symm.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

private theorem test_same_bell (nontrivial : Bool) (u : Fin 4) :
    bornProbability (matrixOfChannel (testChannel nontrivial) (singletBell u)) (singletBell u) =
      if nontrivial then 0 else 1 := by
  simp only [bornProbability, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, testChannel_entry]
  simp_rw [sum_index, Fin.sum_univ_two]
  cases nontrivial <;> fin_cases u <;>
    norm_num [phaseValue, singletBell, Matrix.submatrix_apply, finTwoArrowEquiv,
      bellProjector, bellDensity, bellVector, bellCoefficients, Matrix.vecMulVec,
      complex_sqrt_two_inv_mul_self]

private theorem bell_test_value (nontrivial : Bool) :
    bellDifferenceLaw (matrixOfChannel (testChannel nontrivial)) 0 =
      if nontrivial then 0 else 1 := by
  have hx : ∀ u : Fin 4, u ^^^ (0 : Fin 4) = u := by decide
  change (∑ u : Fin 4, (bornProbability (matrixOfChannel (testChannel nontrivial) (singletBell u))
    (singletBell (u ^^^ (0 : Fin 4)))).re / 4) = _
  simp_rw [hx, test_same_bell]
  cases nontrivial <;> norm_num [Fin.sum_univ_four]

private theorem xor_total (m : JointTable) :
    ∑ k, xorWeight m k = ∑ i, ∑ j, m i j := by
  have hinv : ∀ i k : Fin 4, i ^^^ (i ^^^ k) = k := by decide
  unfold xorWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  exact Equiv.sum_comp (Function.Involutive.toPerm (fun k : Fin 4 => i ^^^ k) (hinv i)) (m i)

private theorem rejectedLaw : ¬ bellArena.Law bellRejected := by
  intro h
  obtain ⟨m, _, hm, _, hq⟩ := h (testChannel false)
  change (0 : Fin 4 → ℝ) = xorWeight m at hq
  have ht := xor_total m
  rw [← hq, hm] at ht
  simp at ht

private theorem dependence : ObservationalDependence bellSignature bellActual := by
  intro role
  refine ⟨(), testChannel false, testChannel true, ?_⟩
  intro h
  have hzero := congrFun h (0 : Fin 4)
  change bellDifferenceLaw (matrixOfChannel (testChannel false)) 0 =
    bellDifferenceLaw (matrixOfChannel (testChannel true)) 0 at hzero
  norm_num [bell_test_value] at hzero

def bellSource : Registration bellArena (type_of% @universal_pauli_calibration) where
  actual := bellActual
  bridge := Iff.rfl
  variation := ⟨@universal_pauli_calibration, bellRejected, rejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity bellArena.Law
    bellActual bellRejected rejectedLaw
  dependence := dependence

def bellRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@universal_pauli_calibration) (Realization bellSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell.bellUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell.bellSource
  realizationSource := none
  generated := false
  arena := .source ⟨bellArena⟩
  objectArena := .source ⟨bellArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source bellArena ⟨bellSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize bellSignature
    (fun _ _ channel => bellDifferenceLaw (matrixOfChannel channel)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell
