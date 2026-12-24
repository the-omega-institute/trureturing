import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound

set_option autoImplicit false
noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound (sharp_matching_scalar)

namespace Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound

abbrev scalarSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ × ℝ × ℝ) (fun _ => ℝ)

def scalarActual : Realization scalarSignature :=
  realize scalarSignature
    (fun _ _ p => (3 / 4 : ℝ) * (-4 * p.1 ^ 2 + 2 * p.2.2 * (p.1 + p.2.1)))
    (fun e => nomatch e)

def scalarRejected : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev scalarArena : Arena where
  signature := scalarSignature
  Law model := ∀ (profile : ℝ × ℝ × ℝ) (_ : profile.2.1 ^ 2 + 2 * profile.2.2 ^ 2 ≤ 1),
    let gain := model.readout () () profile
    gain ≤ 3 * (1 + Real.sqrt 129) / 64 ∧
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 3 * a ^ 2 ≤ 1 ∧
        b ^ 2 + 2 * c ^ 2 = 1 ∧
        (3 / 4 : ℝ) * (-4 * a ^ 2 + 2 * c * (a + b)) = 3 * (1 + Real.sqrt 129) / 64

private theorem scalarRejectedLaw : ¬ scalarArena.Law scalarRejected := by
  intro h
  have hbound := (h (0, 0, 0) (by norm_num)).1
  change (1 : ℝ) ≤ 3 * (1 + Real.sqrt 129) / 64 at hbound
  have hs : Real.sqrt 129 < (12 : ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  linarith

private theorem scalarDependence : ObservationalDependence scalarSignature scalarActual := by
  intro role
  refine ⟨(), (0, 0, 0), (1 / 8, 0, 1 / 2), ?_⟩
  change (3 / 4 : ℝ) * (-4 * 0 ^ 2 + 2 * 0 * (0 + 0)) ≠
    (3 / 4 : ℝ) * (-4 * (1 / 8) ^ 2 + 2 * (1 / 2) * (1 / 8 + 0))
  norm_num

def scalarSource : Registration scalarArena (type_of% @sharp_matching_scalar) where
  actual := scalarActual
  bridge := Iff.rfl
  variation := ⟨@sharp_matching_scalar, scalarRejected, scalarRejectedLaw⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity scalarArena.Law
    scalarActual scalarRejected scalarRejectedLaw
  dependence := scalarDependence

def scalarRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@sharp_matching_scalar) (Realization scalarSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound.scalarUnit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound.scalarSource
  realizationSource := none
  generated := false
  arena := .source ⟨scalarArena⟩
  objectArena := .source ⟨scalarArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scalarArena ⟨scalarSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature
    (fun _ _ p => (3 / 4 : ℝ) * (-4 * p.1 ^ 2 + 2 * p.2.2 * (p.1 + p.2.1)))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound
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

end Reg.D5.S3.Quantum.AURICOmega.HopfTransport.PauliMatchingScalarBound
