import D5.S3.Quantum.AURICOmega.NativeClock.InertMomentForcing
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.NativeClock.InertMomentForcing

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.InertMomentForcing
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentPopulations

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p d N : ℕ), p.Prime → p % 4 = 3 → 7 ≤ p → (p+3)/2 ≤ d →
    N ∈ addressCounts d → p ∣ R.readout () () N

private def actual : Realization signature :=
  realize signature (fun _ _ N => N) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hdiv : 7 ∣ (1 : ℕ) := h 7 5 0 (by decide) (by decide) (by decide)
    (by decide) (addressCounts 5).zero_mem
  exact (by decide : ¬ 7 ∣ (1 : ℕ)) hdiv

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def source : Registration arena (type_of% (@inert_dvd_of_address_count)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨inert_dvd_of_address_count, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@inert_dvd_of_address_count) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.NativeClock.InertMomentForcing.inert_dvd_of_address_count.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.NativeClock.InertMomentForcing.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.InertMomentForcing
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.NativeClock.InertMomentForcing
