import D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentInertOnset
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentInertOnset

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentInertOnset
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentPopulations

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p d : ℕ), p.Prime → 7 ≤ p → p % 4 = 3 →
    ((∀ N ∈ addressCounts d, 0 < N → R.readout () () p ∣ N) ↔ (p + 3) / 2 ≤ d)

private def actual : Realization signature :=
  realize signature (fun _ _ p => p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hfalse := (h 7 0 (by decide) le_rfl (by decide)).mp (fun N _ _ => by
    change 1 ∣ N
    exact one_dvd _)
  norm_num at hfalse

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def source : Registration arena (type_of% (@sharp_inert_onset)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨sharp_inert_onset, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@sharp_inert_onset) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentInertOnset.sharp_inert_onset.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentInertOnset.source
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
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentInertOnset
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentInertOnset
