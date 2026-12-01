import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Observer.Tomography.AdaptiveQuarterObserver
import Mathlib.Algebra.Order.Ring.InjSurj
import Mathlib.Algebra.Ring.ULift
import Mathlib.Order.ULift

namespace Reg.D5.S3.Observer.Tomography.AdaptiveQuarterObserver

open LeanInformationAudit
open _root_.D5.S3.Observer.Tomography.AdaptiveQuarterObserver
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.UniverseSingleReadout (signature sensitivity)
open Classical

noncomputable section
universe u

/-- Fix the scalar domain and the first mean. The state is the fourth observed mean. -/
abbrev Params := Σ K : Type u, K
abbrev sig := signature Params.{u} (fun p => p.1) (fun p => p.1)

def actual : Realization sig.{u} :=
  realize sig (fun _ _ w => w) (fun e => nomatch e)

/-- An observer who always reports the first mean in place of the fourth. -/
def repeated : Realization sig.{u} :=
  realize sig (fun _ p _ => p.2) (fun e => nomatch e)

abbrev arena : Arena where
  signature := sig.{u}
  Law r := ∀ {K : Type u} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y z w c s c' s' : K), Trace x y z (r.readout () ⟨K, x⟩ w) c s →
    Trace x y z w c' s' → c = c' ∧ s = s'

private abbrev Z := ULift.{u} ℤ
private local instance : IsStrictOrderedRing Z.{u} :=
  Function.Injective.isStrictOrderedRing ULift.down rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    Iff.rfl Iff.rfl

private theorem repeated_law : ¬ arena.{u}.Law repeated := by
  intro h
  have identity : Trace (1 : Z.{u}) 1 1 1 1 0 := by
    refine ⟨0, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  have quarter : Trace (1 : Z.{u}) 1 1 (-1) 0 1 := by
    refine ⟨0, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  exact one_ne_zero (h 1 1 1 (-1) 1 0 0 1 identity quarter).1

private theorem dependence : ObservationalDependence sig.{u} actual := by
  intro i
  exact ⟨⟨Z, 1⟩, (1 : Z.{u}), (-1 : Z.{u}), by change (1 : Z.{u}) ≠ -1; norm_num⟩

def source_registration : Registration arena.{u} (type_of% (@trace_identifies.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@trace_identifies.{u}, repeated, repeated_law⟩
  sensitivity := sensitivity _ actual repeated repeated_law
  dependence := dependence

def trace_identifies_registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, _, 0, 0}
      (@trace_identifies.{u}) (Realization sig.{u}) Type Unit where
  unitName := `D5.S3.Observer.Tomography.AdaptiveQuarterObserver.trace_identifies.__information_unit
  realizationName := `Reg.D5.S3.Observer.Tomography.AdaptiveQuarterObserver.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Tomography.AdaptiveQuarterObserver
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
                "body", "body", "body", "body", "body", "body", "domain", "fn", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Observer.Tomography.AdaptiveQuarterObserver
