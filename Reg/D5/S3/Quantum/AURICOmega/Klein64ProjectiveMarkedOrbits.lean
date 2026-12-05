import D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observations of the projective orbit count as the allowed
frame group changes. -/

namespace Reg.D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits

open _root_.D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits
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

private theorem erased_fails : ¬ (arena 14 11).Law (observe (fun _ => 14)) := by
  intro law
  exact (by decide : (14 : ℕ) ≠ 11) (law true)

def source : Registration (arena 14 11) (type_of% @projective_marked_orbit_count) where
  actual := observe projectiveOrbitCount
  bridge := Iff.rfl
  variation := ⟨projective_marked_orbit_count, observe (fun _ => 14), erased_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity (arena 14 11).Law (observe projectiveOrbitCount)
      (observe (fun _ => 14)) erased_fails
  dependence := by
    intro _
    refine ⟨(), false, true, ?_⟩
    change projectiveOrbitCount false ≠ projectiveOrbitCount true
    rw [projective_marked_orbit_count false, projective_marked_orbit_count true]
    decide

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projective_marked_orbit_count) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits.projective_marked_orbit_count.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena 14 11⟩
  objectArena := .source ⟨arena 14 11⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source (arena 14 11) ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ full => projectiveOrbitCount full) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits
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

end Reg.D5.S3.Quantum.AURICOmega.Klein64ProjectiveMarkedOrbits
