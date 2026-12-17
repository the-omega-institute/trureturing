import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentSplitOnset
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentSplitOnset

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentSplitOnset
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentPopulations

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p d : ℕ), p.Prime → p % 4 = 1 →
    ∃ N ∈ addressCounts d, 0 < N ∧ ¬ R.readout () () p ∣ N

private def actual : Realization signature :=
  realize signature (fun _ _ p => p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  obtain ⟨N, _, _, hnot⟩ := h 5 0 (by decide) (by decide)
  change ¬ 1 ∣ N at hnot
  exact hnot (one_dvd _)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def source : Registration arena (type_of% (@split_prime_population)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨split_prime_population, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@split_prime_population) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentSplitOnset.split_prime_population.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentSplitOnset.source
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
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentSplitOnset
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentSplitOnset
