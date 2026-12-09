import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSharpSingletGap

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open Matrix Finset
open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Foundation.FiniteStateChannel (QuantumChannel)
open _root_.D5.S3.Quantum.Foundation.FiniteKrausChannel (finite_kraus_quantum_channel)
open _root_.D5.S3.Quantum.FiniteDimensional (bornProbability)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUniformBell
  (matrixOfChannel operational_pauli_process_table processTable singletBell)
open _root_.D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (bellProjector)
open _root_.D5.S3.QuantumBounds.CHSHWitness
  (bellDensity bellVector complex_sqrt_two_inv_mul_self)
open _root_.D5.S3.Quantum.QubitWitnesses (bellCoefficients)
open _root_.D5.S3.Quantum.QuantumChannels.SicKFidelity.SicKFidelityPauliWeight (QubitIndex)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSharpSingletGap
  (leftLaw rightLaw matchingCap singletScore sharp_singlet_matching_gap)

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSharpSingletGap

private abbrev Channel := QuantumChannel (QubitIndex 2) (QubitIndex 2)

abbrev matchingSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature (Fin 4) (fun _ => Channel) (fun _ => ℝ)

def matchingActual : Realization matchingSignature :=
  realize matchingSignature (fun _ t channel =>
    let Λ := matrixOfChannel channel
    singletScore Λ t - matchingCap (leftLaw Λ) (rightLaw Λ) t) (fun e => nomatch e)

def matchingRejected : Realization matchingSignature :=
  realize matchingSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev matchingArena : Arena where
  signature := matchingSignature
  Law model := ∀ (t : Fin 4) (channel : Channel) (_ : t ≠ 0),
    let _Λ := matrixOfChannel channel
    let excess := model.readout () t channel
    let bound := 3 * (1 + Real.sqrt 129) / 64
    excess ≤ bound ∧ ∃ attaining : Channel,
      let Φ := matrixOfChannel attaining
      singletScore Φ t - matchingCap (leftLaw Φ) (rightLaw Φ) t = bound

private theorem identity_channel :
    ∃ C : Channel, ∀ M, matrixOfChannel C M = M := by
  let K : Unit → Matrix (QubitIndex 2) (QubitIndex 2) ℂ := fun _ => 1
  have hTP : ∑ k, (K k)ᴴ * K k = 1 := by simp [K]
  obtain ⟨C, hC⟩ := finite_kraus_quantum_channel K hTP
  refine ⟨C, fun M => ?_⟩
  change CStarMatrix.ofMatrix.symm
    (C.toCompletelyPositiveMap (CStarMatrix.ofMatrix M)) = M
  simpa [K] using hC M

private theorem different_bell_probability_zero :
    bornProbability (singletBell 0) (singletBell 1) = 0 := by
  let e := finTwoArrowEquiv (Fin 2)
  let re := Matrix.reindexAlgEquiv ℂ ℂ e
  have htrace (M : Matrix (QubitIndex 2) (QubitIndex 2) ℂ) :
      (re M).trace = M.trace := e.symm.sum_comp fun x => M x x
  have hs (a : Fin 4) : re (singletBell a) = bellProjector (![3, 1, 0, 2] a) := by
    ext i j
    change bellProjector (![3, 1, 0, 2] a) (e (e.symm i)) (e (e.symm j)) = _
    rw [e.apply_symm_apply, e.apply_symm_apply]
  unfold bornProbability
  rw [← htrace, map_mul, hs, hs]
  norm_num [bellProjector, bellDensity, bellVector, bellCoefficients, Matrix.vecMulVec,
    complex_sqrt_two_inv_mul_self, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem identity_excess_nonpositive (C : Channel)
    (hC : ∀ M, matrixOfChannel C M = M) :
    matchingActual.readout () 1 C ≤ 0 := by
  let Λ := matrixOfChannel C
  let m := processTable Λ
  have hm := (operational_pauli_process_table C).1
  have hp (i : Fin 4) : 0 ≤ leftLaw Λ i := by
    calc
      0 ≤ ∑ j, m i j := Finset.sum_nonneg fun j _ => hm.1 i j
      _ = leftLaw Λ i := hm.2.1 i
  have hr (i : Fin 4) : 0 ≤ rightLaw Λ i := by
    calc
      0 ≤ ∑ j, m j i := Finset.sum_nonneg fun j _ => hm.1 j i
      _ = rightLaw Λ i := hm.2.2 i
  have hcap : 0 ≤ matchingCap (leftLaw Λ) (rightLaw Λ) 1 :=
    Finset.sum_nonneg fun i _ => le_min (hp i) (hr (i ^^^ 1))
  have hscore : singletScore Λ 1 = 0 := by
    unfold singletScore Λ
    rw [hC, different_bell_probability_zero, Complex.zero_re]
  change singletScore Λ 1 - matchingCap (leftLaw Λ) (rightLaw Λ) 1 ≤ 0
  rw [hscore, zero_sub]
  exact neg_nonpos.mpr hcap

private theorem matchingRejectedLaw : ¬ matchingArena.Law matchingRejected := by
  intro h
  obtain ⟨C, _⟩ := identity_channel
  have hbound := (h 1 C (by decide)).1
  change (1 : ℝ) ≤ 3 * (1 + Real.sqrt 129) / 64 at hbound
  have hs : Real.sqrt 129 < (12 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

private theorem matchingDependence : ObservationalDependence matchingSignature matchingActual := by
  intro role
  obtain ⟨C, hC⟩ := identity_channel
  obtain ⟨attaining, hEq⟩ := (sharp_singlet_matching_gap 1 C (by decide)).2
  have hbound : 0 < 3 * (1 + Real.sqrt 129) / 64 := by positivity
  refine ⟨1, C, attaining, ne_of_lt ?_⟩
  change matchingActual.readout () 1 C < matchingActual.readout () 1 attaining
  have hright : matchingActual.readout () 1 attaining = 3 * (1 + Real.sqrt 129) / 64 := hEq
  rw [hright]
  exact (identity_excess_nonpositive C hC).trans_lt hbound

def matchingSource : Registration matchingArena (type_of% @sharp_singlet_matching_gap) where
  actual := matchingActual
  bridge := Iff.rfl
  variation := ⟨@sharp_singlet_matching_gap, matchingRejected, matchingRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity matchingArena.Law
    matchingActual matchingRejected matchingRejectedLaw
  dependence := matchingDependence

def matchingRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_singlet_matching_gap) (Realization matchingSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSharpSingletGap.matchingUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSharpSingletGap.matchingSource
  realizationSource := none
  generated := false
  arena := .source ⟨matchingArena⟩
  objectArena := .source ⟨matchingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source matchingArena ⟨matchingSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matchingSignature (fun _ t channel =>
    let Λ := matrixOfChannel channel
    singletScore Λ t - matchingCap (leftLaw Λ) (rightLaw Λ) t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSharpSingletGap
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "value"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingSharpSingletGap
