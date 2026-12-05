import D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation

open _root_.D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ N : ℕ, CubicPopulation N ↔ 1536 ∣ r.readout () () N

private def actual : Realization signature :=
  realize signature (fun _ _ N => N) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hpop : CubicPopulation 1 := (h 1).mpr (Nat.dvd_zero 1536)
  exact (by decide : ¬ 1536 ∣ (1 : ℕ)) ((native_cubic_population_iff 1).mp hpop)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def source : Registration arena (type_of% (@native_cubic_population_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨native_cubic_population_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@native_cubic_population_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation.native_cubic_population_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
namespace Count

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {N : ℕ} {xs : List ℚ}, (∀ x ∈ xs, Native x) →
    xs.sum = (N : ℚ) / 2 →
    (xs.map fun x => x^3).sum = 23 * (N : ℚ) / 128 →
    1536 ∣ r.readout () () N

private def actual : Realization signature :=
  realize signature (fun _ _ N => N) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hd := h (N := 0) (xs := []) (by simp) (by norm_num) (by norm_num)
  exact (by decide : ¬ 1536 ∣ (1 : ℕ)) hd

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def source : Registration arena (type_of% (@native_cubic_count)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@native_cubic_count, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@native_cubic_count) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation.native_cubic_count.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation.Count.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Count

namespace Circle

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℚ) (fun _ => ℚ)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ {x : ℚ}, Native x →
    ∃ (d : ℕ) (a b : ℤ), d.Coprime 384 ∧
      r.readout () () x * d = a ∧ a^2 + b^2 = (d : ℤ)^2

private def actual : Realization signature :=
  realize signature (fun _ _ N => N) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => (1 / 2 : ℚ)) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hn : Native 1 := ⟨0, 1, by decide, by decide, by decide, by norm_num [clock]⟩
  obtain ⟨d, a, _, hd, ha, _⟩ := h hn
  change (1 / 2 : ℚ) * d = a at ha
  have hdQ : (d : ℚ) = 2 * (a : ℚ) := by linarith
  have hdZ : (d : ℤ) = 2 * a := by exact_mod_cast hdQ
  have hd2 : 2 ∣ d := Int.natCast_dvd_natCast.mp ⟨a, hdZ⟩
  have hdGcd := Nat.dvd_gcd hd2 (by decide : 2 ∣ 384)
  rw [hd.gcd_eq_one] at hdGcd
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℚ) ≠ 1; decide⟩

def source : Registration arena (type_of% (@native_circle_denominator)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@native_circle_denominator, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@native_circle_denominator) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation.native_circle_denominator.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation.Circle.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => N) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Circle

end Reg.D5.S3.Quantum.AURICOmega.OctarconNativeCubicPopulation
