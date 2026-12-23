import LeanInformationAuditInterface.Contract.Registration
import D5.S3.ObserverMemory.Dynamics.RationalCompressionDilation
import Reg.Support.SingleDependentReadout

/-! Source registration for the sharp auxiliary dimension readout. -/

open LeanInformationAudit Matrix
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.RationalCompressionDilation

namespace Reg.D5.S3.ObserverMemory.Dynamics.RationalCompressionDilation

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Nat) (fun _ => Nat)

def actual : Realization signature :=
  realize signature (fun _ _ m => m + 4) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ m n : Nat,
    (∃ R : Matrix (Fin (m + 1) ⊕ Fin n) (Fin (m + 1) ⊕ Fin n) ℚ,
      R.transpose = R ∧ R * R = R ∧ R.toBlocks₁₁ = sharpCompression m) ↔
      r.readout () () m ≤ n

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have impossible := (sharp_projection_dimension 0 0).mp ((h 0 0).mpr Nat.le.refl)
  omega

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  exact ⟨(), 0, 1, by decide⟩

def family : Registration arena (type_of% @sharp_projection_dimension) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_projection_dimension, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := actual_dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_projection_dimension) (Realization signature) Unit Unit where
  unitName := .str `RationalCompressionDilation.sharp_projection_dimension "__information_unit"
  realizationName := `Reg.D5.S3.ObserverMemory.Dynamics.RationalCompressionDilation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ m => m + 4) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ObserverMemory.Dynamics.RationalCompressionDilation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ObserverMemory.Dynamics.RationalCompressionDilation
