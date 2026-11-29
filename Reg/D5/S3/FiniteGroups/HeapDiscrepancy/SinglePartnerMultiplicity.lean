import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.FiniteGroups.HeapDiscrepancy.SinglePartnerMultiplicity

/-! Vary the initial depth while measuring an adjacent one-partner ratio. -/

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.SinglePartnerMultiplicity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SinglePartnerMultiplicity

private abbrev sig := Reg.Support.UniverseSingleReadout.signature ℕ (fun _ => ℕ) (fun _ => ℚ)

private def ratio : Realization sig :=
  realize sig (fun _ i t => reading (2*i+1) t) (fun a => nomatch a)

private def indexOnly : Realization sig :=
  realize sig (fun _ i _ => (i : ℚ)) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ m : ℕ, ∃ z : ℚ, ∀ i : ℕ, i < m → ∃ t : ℕ, R.readout () i t = z

private theorem fails : ¬ arena.Law indexOnly := by
  intro law
  obtain ⟨z, hz⟩ := law 2
  obtain ⟨_, hzero⟩ := hz 0 (by decide)
  obtain ⟨_, hone⟩ := hz 1 (by decide)
  change (0:ℚ) = z at hzero
  change (1:ℚ) = z at hone
  linarith

private theorem depends : ObservationalDependence sig ratio := by
  intro role
  refine ⟨0, 0, 1, ?_⟩
  change reading 1 0 ≠ reading 1 1
  norm_num [reading]

def family : Registration arena (type_of% arbitrarily_many_distances) where
  actual := ratio
  bridge := Iff.rfl
  variation := ⟨arbitrarily_many_distances, indexOnly, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := depends

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    arbitrarily_many_distances (Realization sig) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SinglePartnerMultiplicity.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SinglePartnerMultiplicity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig ratio.readout ratio.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.SinglePartnerMultiplicity
    definition := none
    coordinates := #[2]
    readouts := #[{
      path := #["body", "arg", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.SinglePartnerMultiplicity
