import D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleRadix
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleRadix

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleRadix
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.NativeMomentPopulations

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (p d : ℕ), p.Prime →
    (R.readout () () p ∣ Nat.setGcd (addressCounts d : Set ℕ) ↔ onsetReached p d)

private def actual : Realization signature :=
  realize signature (fun _ _ p => p) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact (by norm_num [onsetReached] : ¬ onsetReached 2 0) ((h 2 0 (by decide)).mp (one_dvd _))

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def source : Registration arena (type_of% (@prime_dvd_population_gcd_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨prime_dvd_population_gcd_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@prime_dvd_population_gcd_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleRadix.prime_dvd_population_gcd_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleRadix.source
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
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleRadix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace BaseReadout

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (d B : ℕ), 2 ≤ B →
    (∀ p : ℕ, p.Prime →
      (p ∣ Nat.setGcd (addressCounts d : Set ℕ) ↔ onsetReached p d)) ∧
    ((∃ h : ℕ, 0 < h ∧ (R.readout () () B)^h ∈ addressCounts d) ↔
      ∀ p : ℕ, p.Prime → onsetReached p d → p ∣ B) ∧
    ((∃ h₀ : ℕ, ∀ h ≥ h₀, B^h ∈ addressCounts d) ↔
      ∀ p : ℕ, p.Prime → onsetReached p d → p ∣ B)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hall : ∀ p : ℕ, p.Prime → onsetReached p 1 → p ∣ (2 : ℕ) := by
    intro p _ hp
    have he : p = 2 := by unfold onsetReached at hp; omega
    simp [he]
  obtain ⟨k, _, hk⟩ := ((h 1 2 (by decide)).2.1).mpr hall
  have hOne : (1 : ℕ) ∈ addressCounts 1 := by
    change (1 : ℕ)^k ∈ addressCounts 1 at hk
    simpa only [one_pow] using hk
  exact (by decide : ¬ 2 ∣ (1 : ℕ)) (two_onset.1 1 hOne)

def source : Registration arena (type_of% (@exact_native_circle_radix)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨exact_native_circle_radix, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@exact_native_circle_radix) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleRadix.exact_native_circle_radix.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleRadix.BaseReadout.source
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
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleRadix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg", "fn", "arg", "arg",
        "body", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end BaseReadout

end Reg.D5.S3.Quantum.AURICOmega.NativeClock.NativeCircleRadix
