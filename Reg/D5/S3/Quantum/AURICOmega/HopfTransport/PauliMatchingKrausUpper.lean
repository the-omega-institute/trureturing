import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingKrausUpper

set_option autoImplicit false
noncomputable section

open Matrix
open scoped BigOperators
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingBiasedBell (PairMatrix singletBell)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliCouplingUnequal (HasMarginals)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliBellKrausSectors (normalizedPauliWeight)
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingKrausUpper (kraus_matching_upper)
open _root_.D5.S3.Quantum.FiniteDimensional (bornProbability)
open _root_.D5.S3.Quantum.Information.EntanglementDistanceBellDiagonalRefutation (bellProjector)
open _root_.D5.S3.QuantumBounds.CHSHWitness
  (bellDensity bellVector complex_sqrt_two_inv_mul_self)
open _root_.D5.S3.Quantum.QubitWitnesses (bellCoefficients)

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingKrausUpper

universe u

private abbrev Params := Σ κ : Type u, Σ _ : Fintype κ, Σ _ : Fin 4 → ℝ, Σ _ : Fin 4 → ℝ, Fin 4

private abbrev Family (p : Params.{u}) : Type u := p.1 → PairMatrix

abbrev excessSignature : Signature.{u+1,u,0,0,0} :=
  Reg.Support.UniverseSingleReadout.signature Params.{u} Family.{u} (fun _ => ℝ)

private def actualExcess (params : Params.{u}) (K : Family.{u} params) : ℝ :=
  let ⟨_, finite, p, r, t⟩ := params
  letI := finite
  (∑ k, (bornProbability (K k * singletBell 0 * (K k)ᴴ) (singletBell t)).re) -
    ∑ i, min (p i) (r (i ^^^ t))

def excessActual : Realization excessSignature.{u} :=
  realize excessSignature (fun _ params K => actualExcess params K) (fun e => nomatch e)

def excessRejected : Realization excessSignature.{u} :=
  realize excessSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev excessArena : Arena where
  signature := excessSignature.{u}
  Law model := ∀ {κ : Type u} [finite : Fintype κ] (p r : Fin 4 → ℝ) (t : Fin 4)
      (K : κ → PairMatrix) (_ : ∑ k, (K k)ᴴ * K k = 1)
      (_ : HasMarginals p r (fun i j => ∑ k, normalizedPauliWeight (K k) i j)),
    let excess := model.readout () ⟨κ, finite, p, r, t⟩ K
    excess ≤ 3 * (1 + Real.sqrt 129) / 64

private theorem excessRejectedLaw : ¬ excessArena.{u}.Law excessRejected := by
  intro h
  let K : ULift.{u} Unit → PairMatrix := fun _ => 1
  let w (i j : Fin 4) := ∑ k, normalizedPauliWeight (K k) i j
  have hTP : ∑ k, (K k)ᴴ * K k = 1 := by simp [K]
  have hm : HasMarginals (fun i => ∑ j, w i j) (fun j => ∑ i, w i j) w :=
    ⟨fun i j => Finset.sum_nonneg (fun k _ => Complex.normSq_nonneg _), fun _ => rfl, fun _ => rfl⟩
  have hbound := h _ _ 0 K hTP hm
  change (1 : ℝ) ≤ 3 * (1 + Real.sqrt 129) / 64 at hbound
  have hs : Real.sqrt 129 < (12 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

private theorem identityBorn :
    bornProbability ((1 : PairMatrix) * singletBell 0 * (1 : PairMatrix)ᴴ) (singletBell 0) = 1 := by
  simp only [one_mul, conjTranspose_one, mul_one]
  norm_num [bornProbability, singletBell, bellProjector, bellDensity, bellVector,
    bellCoefficients, Matrix.vecMulVec, complex_sqrt_two_inv_mul_self, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private abbrev unitParams : Params.{u} :=
  ⟨ULift.{u} Unit, inferInstance, 0, 0, 0⟩

private theorem excessDependence : ObservationalDependence excessSignature.{u} excessActual := by
  intro role
  refine ⟨unitParams, fun _ => 1, fun _ => 0, ?_⟩
  change ((∑ _ : ULift.{u} Unit,
    (bornProbability ((1 : PairMatrix) * singletBell 0 * (1 : PairMatrix)ᴴ) (singletBell 0)).re) -
      ∑ _ : Fin 4, min (0 : ℝ) 0) ≠
    ((∑ _ : ULift.{u} Unit,
    (bornProbability ((0 : PairMatrix) * singletBell 0 * (0 : PairMatrix)ᴴ) (singletBell 0)).re) -
      ∑ _ : Fin 4, min (0 : ℝ) 0)
  rw [identityBorn]
  simp [bornProbability]

def excessSource : Registration excessArena.{u} (type_of% @kraus_matching_upper.{u}) where
  actual := excessActual
  bridge := Iff.rfl
  variation := ⟨@kraus_matching_upper.{u}, excessRejected, excessRejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity excessArena.Law
    excessActual excessRejected excessRejectedLaw
  dependence := excessDependence

def excessRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@kraus_matching_upper.{u}) (Realization excessSignature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingKrausUpper.excessUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingKrausUpper.excessSource
  realizationSource := none
  generated := false
  arena := .source ⟨excessArena.{u}⟩
  objectArena := .source ⟨excessArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source excessArena ⟨excessSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout :=
    some (realize excessSignature.{u} (fun _ params K => actualExcess params K)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingKrausUpper
    definition := none
    coordinates := #[0, 2, 3, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingKrausUpper
