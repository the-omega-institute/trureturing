import D5.S3.Geometry.UnitQuaternions.ConeAddressOrbitCounts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The number of unordered pairs varies with the residual corner action. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressOrbitCounts

open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressOrbitCounts
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => (Fin 11)) (fun _ => ℕ)

private def observe (count : (Fin 11) → ℕ) : Realization signature :=
  realize signature (fun _ _ full => count full) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ full : (Fin 11), R.readout () () full = ([36,24,20,14,10,12,16,13,9,6,6] : List Nat)[full.val]!

private theorem erased_fails : ¬ arena.Law (observe (fun _ => 36)) := by
  intro law
  exact (by decide : (36 : ℕ) ≠ 6) (law 10)

def source : Registration arena (type_of% @unordered_orbit_counts) where
  actual := realize signature (fun _ _ full => classCount full) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨unordered_orbit_counts, observe (fun _ => 36), erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law (observe classCount)
      (observe (fun _ => 36)) erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 10, ?_⟩
    change classCount 0 ≠ classCount 10
    rw [unordered_orbit_counts 0, unordered_orbit_counts 10]
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unordered_orbit_counts) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.ConeAddressOrbitCounts.unordered_orbit_counts.__information_unit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressOrbitCounts.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ full => classCount full) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressOrbitCounts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressOrbitCounts
