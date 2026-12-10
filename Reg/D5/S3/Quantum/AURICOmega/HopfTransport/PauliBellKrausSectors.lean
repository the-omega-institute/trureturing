import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell
  (PairMatrix singletBell)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors
  (SectorIdentities bellShift bell_kraus_sector_decomposition)
open _root_.D5.S3.Quantum.FiniteDimensional (bornProbability)
open _root_.D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (bellProjector)
open _root_.D5.S3.QuantumBounds.CHSHWitness
  (bellDensity bellVector complex_sqrt_two_inv_mul_self)
open _root_.D5.S3.Quantum.QubitWitnesses (bellCoefficients)

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors

universe u

private abbrev Params := Σ κ : Type u, Σ _ : Fintype κ, Σ _ : Fin 4, Fin 4

private abbrev Family (p : Params.{u}) : Type u := p.1 → PairMatrix

abbrev transitionSignature : Signature.{u+1,u,0,0,0} :=
  Reg.Support.UniverseSingleReadout.signature Params.{u} Family.{u} (fun _ => ℂ)

private def actualBorn (p : Params.{u}) (K : Family.{u} p) : ℂ :=
  let ⟨_, finite, a, b⟩ := p
  letI := finite
  ∑ s, bornProbability (K s * singletBell a * (K s)ᴴ) (singletBell b)

def transitionActual : Realization transitionSignature.{u} :=
  realize transitionSignature (fun _ p K => actualBorn p K) (fun e => nomatch e)

def transitionRejected : Realization transitionSignature.{u} :=
  realize transitionSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev transitionArena : Arena where
  signature := transitionSignature.{u}
  Law model := ∀ {κ : Type u} [finite : Fintype κ] (a b : Fin 4) (K : κ → PairMatrix),
    let transition := model.readout () ⟨κ, finite, a, b⟩ K
    SectorIdentities a b K transition

private abbrev unitParams : Params.{u} :=
  ⟨ULift.{u} Unit, inferInstance, 0, 0⟩

private theorem identityBorn :
    transitionActual.{u}.readout () unitParams (fun _ => 1) = 1 := by
  change (∑ _ : ULift.{u} Unit, bornProbability ((1 : PairMatrix) * singletBell 0 *
    (1 : PairMatrix)ᴴ) (singletBell 0)) = 1
  simp only [one_mul, conjTranspose_one, mul_one, Fintype.sum_unique]
  norm_num [bornProbability, singletBell, bellProjector, bellDensity, bellVector,
    bellCoefficients, Matrix.vecMulVec, complex_sqrt_two_inv_mul_self, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem zeroBorn :
    transitionActual.{u}.readout () unitParams (fun _ => 0) = 0 := by
  change (∑ _ : ULift.{u} Unit, bornProbability ((0 : PairMatrix) * singletBell 0 *
    (0 : PairMatrix)ᴴ) (singletBell 0)) = 0
  simp [bornProbability]

private theorem transitionRejectedLaw : ¬ transitionArena.{u}.Law transitionRejected := by
  intro h
  let K : ULift.{u} Unit → PairMatrix := fun _ => 1
  have actual := @bell_kraus_sector_decomposition.{u} (ULift.{u} Unit) _ 0 0 K
  have wrong := @h (ULift.{u} Unit) _ 0 0 K
  have hactual := actual.1 (0 : Fin 4)
  have hwrong := wrong.1 (0 : Fin 4)
  have hx : (0 : Fin 4) ^^^ 0 = 0 := rfl
  simp only [hx] at hactual hwrong
  change _ = transitionActual.readout () unitParams K at hactual
  change _ = (0 : ℂ) at hwrong
  have hone : transitionActual.{u}.readout () unitParams K = 1 := identityBorn
  have hbad : (1 : ℂ) = 0 := hone.symm.trans (hactual.symm.trans hwrong)
  exact one_ne_zero hbad

private theorem transitionDependence :
    ObservationalDependence transitionSignature.{u} transitionActual := by
  intro role
  refine ⟨unitParams, fun _ => 1, fun _ => 0, ?_⟩
  change transitionActual.readout () unitParams (fun _ => 1) ≠
    transitionActual.readout () unitParams (fun _ => 0)
  rw [identityBorn, zeroBorn]
  exact one_ne_zero

def transitionSource :
    Registration transitionArena.{u} (type_of% @bell_kraus_sector_decomposition.{u}) where
  actual := transitionActual
  bridge := Iff.rfl
  variation := ⟨@bell_kraus_sector_decomposition.{u}, transitionRejected, transitionRejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity transitionArena.Law
    transitionActual transitionRejected transitionRejectedLaw
  dependence := transitionDependence

def transitionRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@bell_kraus_sector_decomposition.{u}) (Realization transitionSignature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors.transitionUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors.transitionSource
  realizationSource := none
  generated := false
  arena := .source ⟨transitionArena.{u}⟩
  objectArena := .source ⟨transitionArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transitionArena ⟨transitionSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout :=
    some (realize transitionSignature.{u} (fun _ p K => actualBorn p K)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors
    definition := none
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


namespace Synthesis

open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors
  (pauliDiagonalKraus bell_diagonal_kraus_synthesis normalizedPauliWeight bellEigenvalue)

private abbrev Params :=
  Σ κ : Type u, Σ _ : Fintype κ, Σ _ : κ → Fin 4, Σ _ : κ → Fin 4, Σ _ : Fin 4, Fin 4

private abbrev Profile (p : Params.{u}) : Type u := p.1 → Fin 4 → ℝ

abbrev synthesisSignature : Signature.{u+1,u,0,0,0} :=
  Reg.Support.UniverseSingleReadout.signature Params.{u} Profile.{u} (fun _ => ℂ)

private def actualBorn (p : Params.{u}) (profile : Profile.{u} p) : ℂ :=
  let ⟨_, finite, i, j, a, b⟩ := p
  letI := finite
  let K := fun s => pauliDiagonalKraus (i s) (j s) (profile s)
  ∑ s, bornProbability (K s * singletBell a * (K s)ᴴ) (singletBell b)

def synthesisActual : Realization synthesisSignature.{u} :=
  realize synthesisSignature (fun _ p profile => actualBorn p profile) (fun e => nomatch e)

def synthesisRejected : Realization synthesisSignature.{u} :=
  realize synthesisSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev synthesisArena : Arena where
  signature := synthesisSignature.{u}
  Law model := ∀ {κ : Type u} [finite : Fintype κ]
    (i j : κ → Fin 4) (a b : Fin 4) (profile : κ → Fin 4 → ℝ)
    (_hbudget : ∀ x, ∑ s, (profile s x)^2 = 1),
    let K := fun s => pauliDiagonalKraus (i s) (j s) (profile s)
    let transition := model.readout () ⟨κ, finite, i, j, a, b⟩ profile
    (∑ s, (K s)ᴴ * K s) = 1 ∧
      transition = (∑ s, if b = a ^^^ (i s ^^^ j s) then ((profile s a ^ 2 : ℝ) : ℂ) else 0) ∧
      ∀ s x y, normalizedPauliWeight (K s) x y =
        if i s ^^^ j s = x ^^^ y then
          Complex.normSq ((∑ u, bellEigenvalue (i s ^^^ x) u * (profile s u : ℂ)) / 4)
        else 0

private def probeLeft (s : ULift.{u} (Fin 2)) : Fin 4 := if s.down = 0 then 0 else 1
private abbrev probeParams : Params.{u} :=
  ⟨ULift.{u} (Fin 2), inferInstance, probeLeft, fun _ => 0, 0, 0⟩

private def probeProfile (pick : Fin 2) (s : ULift.{u} (Fin 2)) (_ : Fin 4) : ℝ :=
  if s.down = pick then 1 else 0

private theorem probeBudget (pick : Fin 2) (x : Fin 4) :
    (∑ s : ULift.{u} (Fin 2), (probeProfile pick s x)^2) = 1 := by
  rw [← (Equiv.ulift : ULift.{u} (Fin 2) ≃ Fin 2).symm.sum_comp
    (fun s => (probeProfile pick s x)^2)]
  fin_cases pick <;> norm_num [Fin.sum_univ_two, probeProfile, Equiv.ulift]

private theorem probeBorn (pick : Fin 2) :
    synthesisActual.{u}.readout () probeParams (probeProfile pick) = if pick = 0 then 1 else 0 := by
  have h := bell_diagonal_kraus_synthesis probeLeft (fun _ => 0) 0 0
    (probeProfile.{u} pick) (probeBudget pick)
  have hb := h.2.1
  change synthesisActual.{u}.readout () probeParams (probeProfile pick) =
    (∑ s : ULift.{u} (Fin 2), if (0 : Fin 4) = 0 ^^^ (probeLeft s ^^^ 0) then
      ((probeProfile pick s 0 ^ 2 : ℝ) : ℂ) else 0) at hb
  rw [hb, ← (Equiv.ulift : ULift.{u} (Fin 2) ≃ Fin 2).symm.sum_comp
    (fun s => if (0 : Fin 4) = 0 ^^^ (probeLeft s ^^^ 0) then
      ((probeProfile pick s 0 ^ 2 : ℝ) : ℂ) else 0)]
  fin_cases pick <;> norm_num [Fin.sum_univ_two, probeLeft, probeProfile, Equiv.ulift]

private theorem synthesisRejectedLaw : ¬ synthesisArena.{u}.Law synthesisRejected := by
  intro h
  have ha := bell_diagonal_kraus_synthesis probeLeft (fun _ => 0) 0 0
    (probeProfile.{u} 0) (probeBudget 0)
  have hz := @h (ULift.{u} (Fin 2)) _ probeLeft (fun _ => 0) 0 0
    (probeProfile.{u} 0) (probeBudget 0)
  have hbad : synthesisActual.{u}.readout () probeParams (probeProfile 0) = 0 :=
    ha.2.1.trans hz.2.1.symm
  rw [probeBorn] at hbad
  exact one_ne_zero hbad

private theorem synthesisDependence :
    ObservationalDependence synthesisSignature.{u} synthesisActual := by
  intro role
  refine ⟨probeParams, probeProfile 0, probeProfile 1, ?_⟩
  change synthesisActual.{u}.readout () probeParams (probeProfile 0) ≠
    synthesisActual.{u}.readout () probeParams (probeProfile 1)
  rw [probeBorn, probeBorn]
  norm_num

def synthesisSource :
    Registration synthesisArena.{u} (type_of% @bell_diagonal_kraus_synthesis.{u}) where
  actual := synthesisActual
  bridge := Iff.rfl
  variation := ⟨@bell_diagonal_kraus_synthesis.{u}, synthesisRejected, synthesisRejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity synthesisArena.Law
    synthesisActual synthesisRejected synthesisRejectedLaw
  dependence := synthesisDependence

def synthesisRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@bell_diagonal_kraus_synthesis.{u}) (Realization synthesisSignature.{u}) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors.Synthesis.synthesisUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors.Synthesis.synthesisSource
  realizationSource := none
  generated := false
  arena := .source ⟨synthesisArena.{u}⟩
  objectArena := .source ⟨synthesisArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source synthesisArena ⟨synthesisSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout :=
    some (realize synthesisSignature.{u} (fun _ p profile => actualBorn p profile)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors
    definition := none
    coordinates := #[0, 2, 3, 4, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Synthesis

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors
