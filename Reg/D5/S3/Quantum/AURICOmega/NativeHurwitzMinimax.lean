import D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Bind the data-only rational fidelity reading to the native statement. -/

open scoped Quaternion

namespace Reg.D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax

open _root_.D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false

private abbrev signature :=
  SingleDependentReadout.signature (Σ _ : ℍ[ℚ], ℍ[ℚ]) (fun _ => ℍ[ℚ]) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ p x => fidelity p.1 p.2 x) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1/2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ u v x : ℍ[ℚ], r.readout () ⟨u,v⟩ x ≠ 1/2

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  exact law 1 1 1 rfl

open _root_.D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (twoSided) in
private theorem actual_readings_differ : fidelity 1 1 0 ≠ fidelity 1 1 1 := by
  simp [fidelity, twoSided]

def fidelitySource : Registration arena (type_of% (@rational_fidelity_ne_half)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨rational_fidelity_ne_half, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    rintro ⟨⟩
    exact ⟨⟨1,1⟩, 0, 1, actual_readings_differ⟩

def fidelityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rational_fidelity_ne_half) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax.rational_fidelity_ne_half.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax.fidelitySource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨fidelitySource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p x => fidelity p.1 p.2 x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.NativeHurwitzMinimax
