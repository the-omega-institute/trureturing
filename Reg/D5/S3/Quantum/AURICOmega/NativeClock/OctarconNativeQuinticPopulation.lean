import D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

noncomputable section
namespace Reg.D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation

open _root_.D5.S3.Quantum.AURICOmega.OctarconNativeClockPopulation

private abbrev signature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => ℕ)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ N : ℕ, QuinticPopulation N ↔ 49545216 ∣ r.readout () () N

private def actual : Realization signature :=
  realize signature (fun _ _ N => N) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hpop : QuinticPopulation 1 := (h 1).mpr (Nat.dvd_zero 49545216)
  exact (by decide : ¬ 49545216 ∣ (1 : ℕ)) ((native_quintic_population_iff 1).mp hpop)

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def source : Registration arena (type_of% (@native_quintic_population_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨native_quintic_population_iff, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@native_quintic_population_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation.native_quintic_population_iff.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation.source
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
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation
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
    (xs.map fun x => x ^ 2).sum = 55 * (N : ℚ) / 192 →
    (xs.map fun x => x ^ 3).sum = 23 * (N : ℚ) / 128 →
    (xs.map fun x => x ^ 4).sum = 2449 * (N : ℚ) / 20480 →
    (xs.map fun x => x ^ 5).sum = 2035 * (N : ℚ) / 24576 →
    49545216 ∣ r.readout () () N

private def actual : Realization signature :=
  realize signature (fun _ _ N => N) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  have hd := h (N := 0) (xs := []) (by simp)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact (by decide : ¬ 49545216 ∣ (1 : ℕ)) hd

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, by change (0 : ℕ) ≠ 1; decide⟩

def source : Registration arena (type_of% (@native_quintic_count)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@native_quintic_count, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@native_quintic_count) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation.native_quintic_count.__information_unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation.Count.source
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
    owner := `D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Count

end Reg.D5.S3.Quantum.AURICOmega.NativeClock.OctarconNativeQuinticPopulation
