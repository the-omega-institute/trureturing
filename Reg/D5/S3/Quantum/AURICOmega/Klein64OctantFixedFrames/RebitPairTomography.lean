import Batteries.Tactic.OpenPrivate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitPairTomography

set_option autoImplicit false

noncomputable section

open Matrix
open scoped Kronecker Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitPairTomography
open _root_.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (nextMatrix)
open private Local Joint rho z from
  D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitPairTomography

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitPairTomography

abbrev separationSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def separationActual : Realization separationSignature :=
  realize separationSignature (fun _ _ c => 2 * c ^ 2 / (2 + c ^ 2)) (fun e => nomatch e)

def separationRejected : Realization separationSignature :=
  realize separationSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev separationArena : Arena where
  signature := separationSignature
  Law model := ∀ c : ℝ,
    let ρplus := rho (R := ℝ) true
    let ρminus := rho (R := ℝ) false
    ρplus.PosSemidef ∧ ρminus.PosSemidef ∧ ρplus.trace = 1 ∧ ρminus.trace = 1 ∧
    (∃ ρ₁ ρ₂ : Joint ℚ,
      ρ₁.map (fun a => (a : ℝ)) = ρplus ∧ ρ₂.map (fun a => (a : ℝ)) = ρminus) ∧
    (∀ A B : Local ℝ, Aᵀ = A → Bᵀ = B →
      (ρplus * (A ⊗ₖ B)).trace = (ρminus * (A ⊗ₖ B)).trace) ∧
    (nextMatrix c ρminus * (z ⊗ₖ z)).trace - (nextMatrix c ρplus * (z ⊗ₖ z)).trace =
      model.readout () () c

private theorem separationRejectedLaw : ¬ separationArena.Law separationRejected := by
  intro h
  have hz := (h 1).2.2.2.2.2.2
  change (nextMatrix 1 (rho false) * (z ⊗ₖ z)).trace -
    (nextMatrix 1 (rho true) * (z ⊗ₖ z)).trace = 0 at hz
  rw [(two_rebit_exact_separation 1).2.2.2.2.2.2] at hz
  norm_num at hz

private theorem separationDependence :
    ObservationalDependence separationSignature separationActual := by
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change 2 * (0 : ℝ) ^ 2 / (2 + 0 ^ 2) ≠ 2 * 1 ^ 2 / (2 + 1 ^ 2)
  norm_num

def separationSource :
    Registration separationArena (type_of% @two_rebit_exact_separation) where
  actual := separationActual
  bridge := Iff.rfl
  variation := ⟨@two_rebit_exact_separation, separationRejected, separationRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity separationArena.Law
    separationActual separationRejected separationRejectedLaw
  dependence := separationDependence

def separationRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@two_rebit_exact_separation) (Realization separationSignature) Unit Unit := {
  unitName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitPairTomography.separationUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitPairTomography.separationSource
  realizationSource := none
  generated := false
  arena := .source ⟨separationArena⟩
  objectArena := .source ⟨separationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source separationArena ⟨separationSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize separationSignature
    (fun _ _ c => 2 * c ^ 2 / (2 + c ^ 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitPairTomography
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "arg", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitPairTomography
