import D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observations of the signed orbit count as the allowed
frame group changes. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits

open _root_.D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Bool) (fun _ => ℕ)

private def observe (count : Bool → ℕ) : Realization signature :=
  realize signature (fun _ _ full => count full) (fun e => nomatch e)

private abbrev arena (evenCount fullCount : ℕ) : Arena where
  signature := signature
  Law R := ∀ full : Bool, R.readout () () full = if full then fullCount else evenCount

private theorem erased_fails : ¬ (arena 44 32).Law (observe (fun _ => 44)) := by
  intro law
  exact (by decide : (44 : ℕ) ≠ 32) (law true)

def source : Registration (arena 44 32) (type_of% @signed_marked_orbit_count) where
  actual := observe signedOrbitCount
  bridge := Iff.rfl
  variation := ⟨signed_marked_orbit_count, observe (fun _ => 44), erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity (arena 44 32).Law (observe signedOrbitCount)
      (observe (fun _ => 44)) erased_fails
  dependence := by
    intro _
    refine ⟨(), false, true, ?_⟩
    change signedOrbitCount false ≠ signedOrbitCount true
    rw [signed_marked_orbit_count false, signed_marked_orbit_count true]
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_marked_orbit_count) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits.signed_marked_orbit_count.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena 44 32⟩
  objectArena := .source ⟨arena 44 32⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (arena 44 32) ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ full => signedOrbitCount full) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits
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

end Reg.D5.S3.Quantum.AURICOmega.Klein64MarkedOrbits
